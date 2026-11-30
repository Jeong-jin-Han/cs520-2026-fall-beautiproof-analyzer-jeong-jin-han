"""Live block editor: the browser asks Lean for the next blocks.

  python3 editor/serve.py File.lean [<project dir>] [--port 8765]
  → open http://localhost:8765

The page is the normal `--editor` page. When a slot is beyond what was explored,
or a witness is typed in, the page posts the Lean it has built so far to /expand.
This server puts that Lean in place of the theorem's `sorry`, runs
`beautiproof --editor` on the result, and returns the new open goals in order.

Two requests change the file itself, and only after Lean re-checks the result
(no errors, every statement and definition unchanged, no block proof lost, a saved proof
itself a block proof; each old version is kept as File.lean.<time>.bak). The server only
answers its own page (a token in the page; Origin and Host checked) — that is the boundary;
on top, it refuses text that looks like more than a tactic proof (a best-effort filter), and
refuses to write when the file changed on disk since it was read:
  /save    a proof built from blocks replaces the theorem's `sorry`
  /macros  saved tactics ("My tactics") are written as macros, and every run of
           their steps in the file is replaced by the tactic's name
"""
import difflib, json, os, re, secrets, shutil, subprocess, sys, tempfile, time
from http.server import BaseHTTPRequestHandler, HTTPServer

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def binary_for(project):
    def ver(p):
        return open(os.path.join(p, "lean-toolchain")).read().strip().split(":")[-1].lstrip("v")
    d = ROOT if ver(project) == ver(ROOT) else os.path.join(ROOT, "tmp", f"tc-{ver(project)}")
    return os.path.join(d, ".lake/build/bin/beautiproof"), d

def run_editor(src_path, project):
    exe, cwd = binary_for(project)
    env = dict(os.environ, LEAN_PATH=os.path.join(project, ".lake/build/lib/lean"))
    out = os.path.join(tempfile.mkdtemp(prefix="bp-live-"), "editor.html")
    p = subprocess.run([exe, os.path.abspath(src_path), "--editor", out], cwd=cwd, env=env,
                       capture_output=True, text=True, timeout=600)
    errors = [l for l in p.stderr.splitlines() if l.startswith("lean error")]
    page = open(out).read() if os.path.exists(out) else ""
    data = json.load(open(out + ".json")) if os.path.exists(out + ".json") else {"theorems": []}
    return page, data, errors + ([p.stderr.strip()] if p.returncode != 0 else [])

def lean_run(path, project, flag):
    exe, cwd = binary_for(project)
    env = dict(os.environ, LEAN_PATH=os.path.join(project, ".lake/build/lib/lean"))
    return subprocess.run([exe, os.path.abspath(path), flag], cwd=cwd, env=env,
                          capture_output=True, text=True, timeout=900)

# what a proof sent from the page may not contain: commands, metaprogramming, IO
# (best effort: the real boundary is the token; `_` counts as a separator, so `by_elab` is caught too)
FORBIDDEN = re.compile(r"#[a-z]|(?<![A-Za-z0-9'])(run_tac|run_cmd|run_elab|run_meta|by_elab|elab|elab_rules|macro|macro_rules|"
                       r"syntax|initialize|unsafe|implemented_by|extern|import|open|set_option|attribute|IO|System|"
                       r"Lean\.Elab|Lean\.Meta|Lean\.Environment|writeModule)(?![A-Za-z0-9'])")
MACRO_NAME = re.compile(r"^bp_[a-z0-9_]{1,40}$")

def not_a_proof(text, col):
    """Why `text` cannot stand in for a `sorry` at column `col` (None if it can)."""
    if FORBIDDEN.search(text):
        return "only tactic proofs can be sent: found " + FORBIDDEN.search(text).group(0)
    for l in text.split("\n")[1:]:
        if l.strip() and len(l) - len(l.lstrip()) < col:
            return "a line leaves the proof (indentation below the proof's column)"
    return None

def checked(old_text, new_text, name, project, new_syntax=(), saved=None):
    """Lean's verdict on a rewrite: None if it may be written, else why not."""
    d = tempfile.mkdtemp(prefix="bp-write-")
    a, b = os.path.join(d, "old_" + name), os.path.join(d, name)
    open(a, "w").write(old_text); open(b, "w").write(new_text)
    pa, pb = lean_run(a, project, "--sigs"), lean_run(b, project, "--sigs")
    if pb.returncode not in (0, 3):           # 3: a `sorry` is left (other exercises); 2: Lean errors
        return "Lean rejects the result: " + (pb.stderr.strip().splitlines() or ["error"])[0][:200]
    def sigs(out):   # declaration ↦ the axioms its proof uses (filling a `sorry` drops sorryAx)
        d = {}
        for l in out.splitlines():
            f = l.split("\t")
            ax = f[-1].startswith("axioms=")
            d["\t".join(f[:-1]) if ax else l] = set(f[-1][8:-1].split(", ")) - {""} if ax else set()
        return d
    sa, sb = sigs(pa.stdout), sigs(pb.stdout)
    if not set(sa) <= set(sb):
        return "a statement or definition would change"
    if any(not sb[k] <= sa[k] for k in sa):
        return "a proof would use a new axiom"
    # a macro adds its parser and its rule, nothing else
    extra = [k.split("\t")[1] if "\t" in k else k for k in set(sb) - set(sa)]
    if any(not any(k in n for k in new_syntax) for n in extra):
        return "the rewrite adds declarations beyond the tactics: " + ", ".join(extra)[:200]
    ga, gb = lean_run(a, project, "--grade"), lean_run(b, project, "--grade")
    try:
        ja, jb = json.loads(ga.stdout), json.loads(gb.stdout)
    except Exception:
        return "--grade did not answer"
    if jb.get("untrusted"):
        return "the result is untrusted: " + str(jb["untrusted"])[:200]
    va = {t["theorem"]: t["verdict"] for t in ja.get("theorems", [])}
    vb = {t["theorem"]: t["verdict"] for t in jb.get("theorems", [])}
    lost = [n for n, v in va.items() if v == "block proof" and vb.get(n) != "block proof"]
    if lost:
        return "no longer a block proof: " + ", ".join(lost)
    if saved is not None:
        mine = [v for n, v in vb.items() if n == saved or n.endswith("." + saved)]
        if mine != ["block proof"]:
            return f"the saved proof of {saved} is not a block proof (--grade: {', '.join(mine) or 'not graded'})"
    return None

STEP = re.compile(r"^(\s*(?:[·.]\s+)?)(\S.*?)\s*$")

def apply_macros(text, macros):
    """Write each saved tactic as a macro; replace every run of its steps (one per line, one
    indentation, the run ending its block or followed by the same indentation) by its name."""
    lines = text.split("\n")
    places, uses = 0, {}
    for m in macros:
        steps = [x.strip() for x in m["lean"].split(";") if x.strip()]
        if len(steps) < 2 or any("\n" in x for x in steps):
            continue
        out, i = [], 0
        while i < len(lines):
            k = STEP.match(lines[i])
            ok = k is not None and k.group(2) == steps[0] and i + len(steps) <= len(lines)
            if ok:
                pre = k.group(1); width = len(pre)
                for j, st in enumerate(steps[1:], 1):
                    kj = STEP.match(lines[i + j])
                    if not kj or kj.group(1) != " " * width or kj.group(2) != st:
                        ok = False; break
            if ok and i + len(steps) < len(lines):
                nxt = lines[i + len(steps)]
                ind = len(nxt) - len(nxt.lstrip())
                if nxt.strip() and ind > width:    # the last step has a block of its own
                    ok = False
            if ok:
                out.append(pre + m["name"]); uses.setdefault(m["name"], len(out) - 1)
                places += 1; i += len(steps)
            else:
                out.append(lines[i]); i += 1
        lines = out
    # each macro goes right before the first declaration that uses it (its names are known
    # there), or at the end of the file when nothing uses it yet
    decl = re.compile(r"^(@\[|private |protected |noncomputable |theorem |lemma |example|def |instance |abbrev )")
    for m in macros:
        if f'macro "{m["name"]}"' in "\n".join(lines):
            continue
        # unhygienic: a saved run is an abbreviation, so `ih` in it means the `ih` where it is used
        defn = f'set_option hygiene false in\nmacro "{m["name"]}" : tactic => `(tactic| ({m["lean"]}))'
        if m["name"] in uses:
            at = next((i for i, l in enumerate(lines) if l.strip() == m["name"] or l.rstrip().endswith(" " + m["name"])), 0)
            while at > 0 and not decl.match(lines[at]):
                at -= 1
            # attributes and a doc comment stay with their declaration
            while at > 0 and (lines[at - 1].startswith("@[") or lines[at - 1].rstrip().endswith("-/")):
                j = at - 1
                if lines[j].rstrip().endswith("-/"):
                    while j > 0 and "/-" not in lines[j]:
                        j -= 1
                at = j
            lines[at:at] = [defn, ""]
        else:
            end = len(lines)
            while end > 0 and (not lines[end - 1].strip() or lines[end - 1].startswith("end ")):
                end -= 1
            lines[end:end] = ["", defn]
    return "\n".join(lines), places

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    port = int(sys.argv[sys.argv.index("--port") + 1]) if "--port" in sys.argv else 8765
    if "--port" in sys.argv:
        args = [a for a in args if a != str(port)]
    src = os.path.abspath(args[0])
    project = os.path.abspath(args[1]) if len(args) > 1 else ROOT
    page, data, errors = run_editor(src, project)
    if errors:
        print("\n".join(errors), file=sys.stderr)
    token = secrets.token_urlsafe(18)      # only the page this server sends knows it
    own = {f"http://127.0.0.1:{port}", f"http://localhost:{port}"}
    def page_of(p):
        return p.replace("</head>", f"<script>window.BP_TOKEN = {json.dumps(token)};</script></head>", 1)
    disk = open(src).read()
    state = {"page": page_of(page), "data": data, "disk": disk, "original": disk.splitlines()}
    live_dir = os.path.join(ROOT, "tmp", "live")
    os.makedirs(live_dir, exist_ok=True)

    def write(new_text, why_not):
        """Keep the old version as File.lean.<time>.bak, write the new one, reload the page's data."""
        if why_not:
            return {"written": False, "why": why_not}
        if open(src).read() != state["disk"]:
            return {"written": False, "why": "the file changed on disk since this page read it: reload the page"}
        bak = src + time.strftime(".%Y%m%d-%H%M%S")
        k = 1
        while os.path.exists(bak + ".bak"):
            k += 1; bak = src + time.strftime(".%Y%m%d-%H%M%S") + f"-{k}"
        shutil.copyfile(src, bak + ".bak")
        open(src, "w").write(new_text)
        diff = "".join(difflib.unified_diff(state["disk"].splitlines(True), new_text.splitlines(True),
                                            os.path.basename(bak) + ".bak", os.path.basename(src)))
        p, state["data"], _ = run_editor(src, project)
        state["page"], state["disk"], state["original"] = page_of(p), new_text, new_text.splitlines()
        return {"written": True, "file": os.path.basename(src), "backup": os.path.basename(bak) + ".bak", "diff": diff}

    class H(BaseHTTPRequestHandler):
        def log_message(self, *a): pass

        def send(self, code, body, ctype):
            b = body.encode()
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(b)))
            self.end_headers()
            self.wfile.write(b)

        def do_GET(self):
            self.send(200, state["page"], "text/html; charset=utf-8")

        def refuse(self, code, why):
            return self.send(code, json.dumps({"written": False, "why": why, "errors": [why], "nodes": []}), "application/json")

        def do_POST(self):
            if self.path not in ("/expand", "/save", "/macros"):
                return self.send(404, "{}", "application/json")
            origin, host = self.headers.get("Origin"), self.headers.get("Host", "")
            if (self.headers.get("X-BP-Token") != token or (origin and origin not in own)
                    or host not in {f"127.0.0.1:{port}", f"localhost:{port}"}):
                return self.refuse(403, "this server answers only the page it served")
            try:
                req = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))))
            except Exception:
                return self.refuse(400, "not JSON")
            old_text = state["disk"]
            if self.path == "/macros":
                ms = req.get("macros")
                if not isinstance(ms, list) or not ms or any(not isinstance(m, dict) or not MACRO_NAME.match(str(m.get("name", "")))
                                                            or not isinstance(m.get("lean"), str) or "\n" in m["lean"]
                                                            or FORBIDDEN.search(m["lean"]) for m in ms):
                    return self.refuse(400, "a saved tactic must be named bp_… and be one line of tactics")
                new_text, places = apply_macros(old_text, ms)
                kinds = ["tactic" + m["name"][:1].upper() + m["name"][1:] for m in req["macros"]]
                r = write(new_text, checked(old_text, new_text, os.path.basename(src), project, kinds))
                r["places"] = places
                return self.send(200, json.dumps(r), "application/json")
            t, proof = req.get("t"), req.get("proof")
            # by name when the page sends one: after a write the server's list moves on, the page's does not
            if isinstance(req.get("name"), str):
                t = next((i for i, x in enumerate(state["data"]["theorems"]) if x["name"] == req["name"]), None)
            if not isinstance(t, int) or not 0 <= t < len(state["data"]["theorems"]) or not isinstance(proof, str):
                return self.refuse(400, "no such goal (already saved?)")
            th = state["data"]["theorems"][t]
            why = not_a_proof(proof, th["col"])
            if why:
                return self.refuse(400, why)
            body = proof.split("\n")
            lines = list(state["original"])
            l = lines[th["line"] - 1]
            lines[th["line"] - 1 : th["line"]] = [l[: th["col"]] + body[0].lstrip()] + body[1:]
            if self.path == "/save":
                new_text = "\n".join(lines) + "\n"
                r = write(new_text, checked(old_text, new_text, os.path.basename(src), project, saved=th["name"]))
                return self.send(200, json.dumps(r), "application/json")
            path = os.path.join(live_dir, os.path.basename(src))
            open(path, "w").write("\n".join(lines) + "\n")
            _, new, errs = run_editor(path, project)
            # the open goals of this theorem, in file order = the order the page emitted `sorry`
            mine = [x for x in new["theorems"] if x["name"] == th["name"]]   # file order already
            for x in mine:
                x["root"]["rel"] = x["line"] - th["line"]     # which line of the sent proof
            nodes = [x["root"] for x in mine]
            # goals opened by one `sorry` (e.g. `all_goals sorry`) share a position: group them
            groups, last = [], None
            for x in mine:
                if (x["line"], x["col"]) != last: groups.append([]); last = (x["line"], x["col"])
                groups[-1].append(x["root"])
            self.send(200, json.dumps({"nodes": nodes, "groups": groups, "errors": errs}), "application/json")

    print(f"BeautiProof live editor: http://localhost:{port}  ({os.path.basename(src)})")
    HTTPServer(("127.0.0.1", port), H).serve_forever()

if __name__ == "__main__":
    main()
