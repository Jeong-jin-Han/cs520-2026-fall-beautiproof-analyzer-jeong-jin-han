"""Smoke gate: GO only if every check passes.

  python3 smoke/gate.py            # fixtures + HTML + HW1 (if present)
"""
import glob, json, os, re, shutil, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, ".lake/build/bin/beautiproof")
HW1 = os.path.join(ROOT, "..", "cs520-2026-fall-hw1-slang-jeong-jin-han")
results = []
METRICS = {}

def check(name, ok, detail=""):
    results.append(ok)
    print(f"  {'PASS' if ok else 'FAIL'}  {name}" + (f"  — {detail}" if detail and not ok else ""))

def run(args, env=None):
    t = time.time()
    p = subprocess.run([BIN] + args, capture_output=True, text=True, env=env, timeout=600)
    return p, time.time() - t

def parse(text):
    steps = []
    for ln in text.splitlines():
        parts = ln.split("\t")
        if len(parts) >= 3 and parts[0] == "" and parts[1] == "why":
            steps[-1]["why"].append(parts[2])
        elif len(parts) >= 3:
            line = int(parts[1].split(":")[0])
            steps.append({"role": parts[0], "line": line, "src": parts[2], "why": []})
    return steps

def g1_fixture(path):
    print(f"G1 roles and reasons — {os.path.relpath(path, ROOT)}")
    p, _ = run([path])
    check("analyzer exits 0", p.returncode == 0, p.stderr[:300])
    check("fixture has no Lean errors", "lean error" not in p.stderr, p.stderr[:300])
    steps = parse(p.stdout)
    tag = {"decide": "DECIDE", "frame": "frame", "mech": "mech"}
    for i, src in enumerate(open(path).read().splitlines(), 1):
        if "-- @" not in src or src.lstrip().startswith("--"):
            continue
        ann = src.split("-- ", 1)[1]
        here = [s for s in steps if s["line"] == i]
        for role in re.findall(r"@(decide|frame|mech)\b", ann):
            got = here[0]["role"] if here else "none"
            check(f"L{i} role {tag[role]}", got == tag[role], f"got {got}: {src.strip()[:60]}")
        for want in re.findall(r"@why:(.+?)(?= @|$)", ann):
            whys = [w for s in here for w in s["why"]]
            check(f"L{i} why ~ {want.strip()}", any(want.strip() in w for w in whys), f"got {whys}")

def g2_html(path):
    print("G2 HTML report")
    out = os.path.join(ROOT, "tmp", "gate-report.html")
    p, _ = run([path, "--html", out])
    check("html written", p.returncode == 0 and os.path.exists(out), p.stderr[:300])
    if not os.path.exists(out):
        return
    h = open(out).read()
    check("has rendered math", h.count('class="m"') > 10)
    check("has folds", h.count("<details") >= 5)
    main = re.sub(r"<pre>.*?</pre>|title=\"[^\"]*\"", "", h, flags=re.S)
    leaked = [w for w in ["simp_all", "omega", ":= by", "&lt;;&gt;", "induction xs"] if w in main]
    check("no raw Lean in the main view", not leaked, f"leaked {leaked}")
    check("C-blocks for branches", h.count('class="cblk') >= 3, f"{h.count('class=\"cblk')}")
    check("colour by knowledge kind", all(f'blk {c}' in h for c in ["logic", "defn", "lemma", "bg"]))
    check("no empty case slots", '<div class="cslot"></div>' not in h)
    check("no blank 'Unpack:'", 'Unpack <span class="m">' not in h or ': </div>' not in h)
    check("decisions inside branches fold", h.count('<details class="case"') >= 1)
    check("stacked blocks", h.count('class="blk ') >= 15)
    check("reads like a proof", "Induction on" in h and "Assume" in h)
    check("one section per theorem", h.count("<section") == 8, f"{h.count('<section')} sections")
    check("no converter fallback '?'", "\\(?" not in h and " ? " not in re.sub(r"<[^>]+>", "", h))

INF = float("inf")
def cost(n):
    if n["routine"]: return 0
    return min([scost(s) for s in n["suggs"]] + [INF])
def scost(s):
    return INF if s["input"] else 1 + sum(cost(k) for k in s["kids"])
def complete(n):
    return cost(n) < INF

def assemble(n, ind):
    """Follow the first suggestion that finishes the proof (same rule as the editor's ★)."""
    pad = " " * ind
    if n["routine"]:
        return [pad + n["routine"]]
    s = min(n["suggs"], key=scost)          # the ★ block: fewest blocks to finish
    if len(s["kids"]) >= 2 and all(k["routine"] for k in s["kids"]):
        rs = list(dict.fromkeys(k["routine"] for k in s["kids"]))
        return [pad + s["lean"] + " <;> " + (rs[0] if len(rs) == 1 else "(first | " + " | ".join(f"({r}; done)" for r in rs) + ")")]
    out = [pad + s["lean"]]
    if len(s["kids"]) == 1:
        k = s["kids"][0]
        if k["pre"]: out.append(pad + k["pre"])
        out += assemble(k, ind)
    else:
        for k in s["kids"]:
            out.append(pad + k["header"]); out += assemble(k, ind + 2)
    return out

def g4_editor(fx=None, env=None, label="fixture", min_done=None):
    print(f"G4 block editor — follow the ★ blocks, then ask Lean ({label})")
    fx = fx or os.path.join(ROOT, "smoke/fixtures/Editor.lean")
    out = os.path.join(ROOT, "tmp", f"gate-editor-{label}.html")
    p, dt = run([fx, "--editor", out], env)
    check("editor written", p.returncode == 0 and os.path.exists(out), p.stderr[:300])
    d = json.load(open(out + ".json"))
    lines = open(fx).read().splitlines()
    done = 0
    for t in sorted(d["theorems"], key=lambda t: -t["line"]):     # bottom-up keeps line numbers valid
        if not complete(t["root"]):
            continue
        body = assemble(t["root"], t["col"])
        l = lines[t["line"] - 1]
        lines[t["line"] - 1 : t["line"]] = [l[: t["col"]] + body[0].lstrip()] + body[1:]
        done += 1
    need = len(d["theorems"]) - 1 if min_done is None else min_done
    check("open goals have a ★ path", done >= need, f"{done}/{len(d['theorems'])}")
    proof = os.path.join(os.path.dirname(fx), f"_gate_proof_{label}.lean")
    open(proof, "w").write("\n".join(lines) + "\n")
    p2, _ = run([proof, "--sigs"], env)
    pg, _ = run([proof, "--grade"], env)
    os.remove(proof)
    graded = {t["theorem"].split(".")[-1]: t["verdict"] for t in json.loads(pg.stdout)["theorems"]} if pg.stdout.strip() else {}
    built = [t["name"] for t in d["theorems"] if complete(t["root"])]
    bad = [n for n in built if graded.get(n) != "block proof"]
    check("what the editor writes is itself a block proof (--grade)", not bad, str([(n, graded.get(n)) for n in bad]))
    # 3 = a sorry is left (the goals that need typed math); 2 would be a Lean error
    check("Lean accepts the block-built proofs (no errors)", p2.returncode in (0, 3), p2.stderr[:400])
    left = sorted(t["name"] for t in d["theorems"] if not complete(t["root"]))
    if label == "fixture":
        check("left open: exactly the goals that need typed math", left == ["add_two", "exists_even"], str(left))
    if label == "practice":
        check("left open: exactly the goal that needs a typed witness", left == ["exists_mem'"], str(left))
    if label in ("hw1", "practice"):
        ns = {"hw1": "TM.", "practice": "Practice."}[label]
        def cites(t):
            orig = "apply " + ns + t["name"].rstrip("'")
            return any(l.strip() == orig for l in assemble(t["root"], 0)) if complete(t["root"]) else False
        cited = [t["name"] for t in d["theorems"] if cites(t)]
        check("no ★ path cites the original of the exercise", not cited, str(cited))
    METRICS[f"editor_{label}"] = f"{done}/{len(d['theorems'])}"
    check("editor is fast (< 40 s)", dt < 40, f"{dt:.1f}s")

HAS_CHROME = shutil.which("google-chrome") is not None

def live_token(port):
    """The token the live editor puts in its page: requests without it are refused."""
    import urllib.request
    h = urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=120).read().decode()
    m = re.search(r'BP_TOKEN = "([^"]+)"', h)
    return m.group(1) if m else ""

def chrome(url):
    p = subprocess.run(["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox",
                        "--virtual-time-budget=30000", "--dump-dom", url], capture_output=True, text=True, timeout=180)
    return p.stdout

def selftest(out, test):
    m = re.search(rf'id="{test}">([^<]*)', out)
    return m.group(1) if m else "no result"

def g6_offline():
    print("G6 editor page — LaTeX → Lean, saved tactics")
    if not HAS_CHROME:
        print("  SKIP  google-chrome not found (the browser checks need it)"); return
    page = "file://" + os.path.join(ROOT, "tmp", "gate-editor-fixture.html")
    out = chrome(page + "#latextest")
    check("LaTeX → Lean translation", 'id="latextest">OK' in out, selftest(out, "latextest"))
    out = chrome(page + "#libtest")
    check("save blocks → My tactics → Lean macro", 'id="libtest">OK' in out, selftest(out, "libtest"))

def g5_live():
    print("G5 live editor — type a witness in the browser, Lean answers")
    if not HAS_CHROME:
        print("  SKIP  google-chrome not found (the browser checks need it)"); return
    import socket, urllib.request
    port = 8799
    srv = subprocess.Popen([sys.executable, os.path.join(ROOT, "editor/serve.py"),
                            os.path.join(ROOT, "smoke/fixtures/Editor.lean"), "--port", str(port)],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        up = False
        for _ in range(120):
            try:
                socket.create_connection(("127.0.0.1", port), timeout=0.5).close(); up = True; break
            except OSError:
                time.sleep(0.5)
        check("server starts", up)
        if not up: return
        # direct API: witness 0 for `∃ n, Even (n + 2)`
        d = json.load(open(os.path.join(ROOT, "tmp", "gate-editor-fixture.html.json")))
        t = next(i for i, th in enumerate(d["theorems"]) if th["name"] == "exists_even")
        col = d["theorems"][t]["col"]
        req = json.dumps({"t": t, "proof": " " * col + "exists 0\n" + " " * col + "sorry"}).encode()
        r = json.load(urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{port}/expand", data=req,
                                                                    headers={"X-BP-Token": live_token(port)}), timeout=120))
        check("Lean returns the next goal", len(r["nodes"]) == 1 and not r["errors"], str(r)[:200])
        check("the next goal can be finished", complete(r["nodes"][0]) if r["nodes"] else False)
        # the real page, driven by headless Chrome
        for test, what in [("livetest", "witness typed in LaTeX → Lean → ★ → proof complete"),
                           ("livetest2", "claim typed in LaTeX → Lean → ★ → proof complete")]:
            out = chrome(f"http://127.0.0.1:{port}/#{test}")
            check(f"browser: {what}", f'id="{test}">OK' in out, selftest(out, test))
    finally:
        srv.terminate()

def g5b_write():
    print("G5b live editor writes the file — /save and /macros, only after Lean re-checks")
    if not HAS_CHROME:
        print("  SKIP  google-chrome not found (the browser checks need it)"); return
    import socket, urllib.request
    d = os.path.join(ROOT, "tmp", "gate-write"); shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    f = os.path.join(d, "Macros.lean"); shutil.copyfile(os.path.join(ROOT, "smoke/fixtures/Macros.lean"), f)
    e = os.path.join(d, "Editor.lean"); shutil.copyfile(os.path.join(ROOT, "smoke/fixtures/Editor.lean"), e)
    def serve(path, port):
        p = subprocess.Popen([sys.executable, os.path.join(ROOT, "editor/serve.py"), path, "--port", str(port)],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        for _ in range(120):
            try:
                socket.create_connection(("127.0.0.1", port), timeout=0.5).close(); return p
            except OSError:
                time.sleep(0.5)
        return p
    import urllib.error
    def post(port, url, body, tok=True, origin=None):
        h = {"X-BP-Token": live_token(port)} if tok else {}
        if origin: h["Origin"] = origin
        try:
            return json.load(urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{port}{url}",
                                                    data=json.dumps(body).encode(), headers=h), timeout=600))
        except urllib.error.HTTPError as err:
            return dict(json.loads(err.read() or b"{}"), status=err.code)
    mac = {"name": "bp_by_rule_even_ss", "lean": "apply Even.ss; apply Even.ss; apply Even.zero"}
    srv = serve(f, 8796)
    try:
        before = open(f).read()
        r1 = post(8796, "/macros", {"macros": [mac]}, tok=False)
        r2 = post(8796, "/macros", {"macros": [mac]}, origin="http://evil.example")
        check("safety: a request without the page's token, or from another origin, is refused",
              r1.get("status") == 403 and r2.get("status") == 403 and open(f).read() == before, f"{r1} {r2}")
        r = post(8796, "/save", {"t": 0, "proof": "apply Even.ss\n#eval IO.println 1"})
        r3 = post(8796, "/expand", {"t": 0, "proof": "exact by_elab do return default"})
        check("safety: text that is more than a tactic proof (#eval, IO, by_elab, a line leaving the proof) is refused",
              r.get("written") is False and "only tactic proofs" in r.get("why", "") and r3.get("status") == 400
              and open(f).read() == before, f"{r} {r3}"[:200])
        r = post(8796, "/save", {"t": 1, "proof": "constructor\n  repeat constructor"})
        check("safety: a proof that is not itself a block proof is not saved",
              r.get("written") is False and "not a block proof" in r.get("why", "") and open(f).read() == before, str(r)[:200])
        r = post(8796, "/save", {"t": 0, "proof": "apply Even.ss\n" + "  apply Even.ss\n" * 3 + "  apply Even.zero"})
        check("save: a block-built proof replaces the `sorry` in the file", r.get("written") is True, str(r)[:200])
        r = post(8796, "/macros", {"macros": [mac]})
        text = open(f).read()
        check("export: the tactic is written into the file and every run of its steps uses it (4)",
              r.get("written") is True and r.get("places") == 4 and text.count("bp_by_rule_even_ss") == 5, str(r)[:200])
        p, _ = run([f, "--grade"])
        gj = json.loads(p.stdout or "{}")
        done = [t for t in gj.get("theorems", []) if t["theorem"] != "even_or"]     # even_or is still `sorry`
        check("the rewritten file: no Lean errors, trusted, every proof still a block proof",
              gj.get("leanErrors") == 0 and gj.get("untrusted") == [] and len(done) == 4 and all(t["verdict"] == "block proof" for t in done),
              f"rc={p.returncode} {[(t['theorem'], t['verdict']) for t in gj.get('theorems', [])]}")
        baks = sorted(x for x in os.listdir(d) if x.startswith("Macros.lean.") and x.endswith(".bak"))
        check("every write keeps its own timestamped backup (2 writes, 2 backups, the first is the original)",
              len(baks) == 2 and open(os.path.join(d, baks[0])).read() == before, str(baks))
        r = post(8796, "/macros", {"macros": [{"name": "omega", "lean": "apply Even.ss; apply Even.zero"}]})
        check("a tactic named like a library tactic is refused and the file is left alone",
              r.get("written") is False and open(f).read() == text, str(r)[:200])
        open(f, "a").write("-- edited elsewhere\n")
        r = post(8796, "/macros", {"macros": [mac]})
        check("safety: if the file changed on disk since the page read it, nothing is written",
              r.get("written") is False and "changed on disk" in r.get("why", "") and open(f).read() == text + "-- edited elsewhere\n", str(r)[:200])
    finally:
        srv.terminate()
    srv = serve(e, 8795)
    try:
        out = chrome("http://127.0.0.1:8795/#writetest")
        check("browser: ☆ then export writes the tactic into the file", 'id="writetest">OK' in out, selftest(out, "writetest"))
    finally:
        srv.terminate()

def g7_pairs():
    print("G7 the verdict, judged like Expecto (safe / complete)")
    fx = os.path.join(ROOT, "smoke/fixtures/Pairs.lean")
    p, _ = run([fx, "--grade"])
    check("--grade exits 1 when something is hidden", p.returncode == 1, str(p.returncode))
    th = json.loads(p.stdout)["theorems"]
    g = {t["theorem"]: t["verdict"] for t in th}
    ok = lambda n: g.get(n) == "block proof"
    hidden = sorted({n.rsplit("_", 1)[0] for n in g if n.endswith("_clean") or n.endswith("_messy")})
    control = sorted({n.rsplit("_", 1)[0] for n in g if n.endswith("_long") or n.endswith("_short")})
    tricks = sorted(n for n in g if "bad" in n or n.startswith("example@"))
    safe = sum(not ok(b + "_messy") for b in hidden) + sum(not ok(n) for n in tricks)
    compl = sum(ok(b + "_clean") for b in hidden) + sum(ok(b + "_long") and ok(b + "_short") for b in control)
    check(f"safe: buried decisions and tricks are flagged ({safe}/{len(hidden) + len(tricks)})", safe == len(hidden) + len(tricks))
    check(f"complete: clean proofs and routine-only short proofs pass ({compl}/{len(hidden) + len(control)})",
          compl == len(hidden) + len(control))
    helpers = [n for n in g if not ("bad" in n or n.startswith("example@") or n.endswith("_messy"))]
    blocked = [n for n in helpers if not ok(n)]
    check(f"every honest theorem of the file passes, helpers included ({len(helpers) - len(blocked)}/{len(helpers)})", not blocked, str(blocked))
    named = all(any(c["uses"] for l in t["hiddenLeaps"] for c in l["hiddenCases"]) for t in th
                if t["theorem"].endswith("_messy"))
    check("every buried case names what its proof term uses", named)
    METRICS["verdict"] = (f"sound {safe}/{len(hidden) + len(tricks)} (buried {len(hidden)}, tricks {len(tricks)}); "
                          f"complete {compl}/{len(hidden) + len(control)} (clean {len(hidden)}, control pairs {len(control)})")
    texts = theorem_texts(fx)
    tx = lambda n: texts.get(n, "")
    bsafe = sum(baseline_flags(tx(b + "_messy")) for b in hidden) + sum(baseline_flags(tx(n)) for n in tricks if n in texts)
    bcompl = sum(not baseline_flags(tx(b + "_clean")) for b in hidden) + \
        sum((not baseline_flags(tx(b + "_long"))) and (not baseline_flags(tx(b + "_short"))) for b in control)
    METRICS["baseline_pairs"] = f"line-shape rule: sound {bsafe}/{len(hidden) + len([n for n in tricks if n in texts])}, complete {bcompl}/{len(hidden) + len(control)}"

def g8_oracle():
    print("G8 rewrite oracle — statements, definitions, axioms")
    src = open(os.path.join(ROOT, "smoke/fixtures/Oracle.lean")).read()
    d = os.path.join(ROOT, "tmp", "oracle"); os.makedirs(d, exist_ok=True)
    def sig(text, name):
        f = os.path.join(d, name); open(f, "w").write(text)
        p, _ = run([f, "--sigs"]); return p.returncode, sorted(p.stdout.splitlines())
    rc0, s0 = sig(src, "A.lean")
    check("original passes", rc0 == 0, str(rc0))
    cases = [("a proof replaced by sorry", src.replace("  apply Even.ss\n  apply Even.ss\n  exact Even.zero", "  sorry"), False),
             ("a new axiom", src + "\naxiom cheat : False\n", False),
             ("a changed definition", src.replace("| x :: xs => x + sum xs", "| x :: xs => sum xs + x"), False),
             ("a statement changed from Nat to Int", src.replace("(1 : Nat) + 1 = 2", "(1 : Int) + 1 = 2"), False),
             ("a changed constructor", src.replace("| ss : Even n → Even (n + 2)", "| ss : Even n → Even (n + 1)")
                 .replace("  apply Even.ss\n  apply Even.ss\n  exact Even.zero", "  repeat constructor"), False),
             ("a changed private definition", src.replace("private def two : Nat := 2", "private def two : Nat := 3"), False),
             ("a false proof with kernel checking off (quoted option name)", KERNEL_OFF + src.replace(
                 "theorem lit : (1 : Nat) + 1 = 2 := by\n  rfl", "set_option debug.«skipKernelTC» true in\ntheorem lit : (1 : Nat) + 1 = 2 := by\n" + RUN_TAC), False),
             ("a tactic redefined by macro_rules", src.replace("theorem two_pos", "macro_rules | `(tactic| decide) => `(tactic| omega)\n\ntheorem two_pos"), False),
             ("a tactic redefined by an attribute", src.replace("theorem two_pos", REDEFINE + "\ntheorem two_pos"), False),
             ("macro_rules only in a comment", src + "\n-- macro_rules | `(tactic| decide) => `(tactic| omega)\n", True),
             ("a proof-only change", src.replace("  apply Even.ss\n  apply Even.ss\n  exact Even.zero",
                                                  "  exact Even.ss (Even.ss Even.zero)"), True),
             ("a proof-only change with other standard axioms", src.replace("a - a = 0 := by\n  omega", "a - a = 0 := by\n  simp"), True)]
    for i, (what, text, accept) in enumerate(cases):
        rc, s1 = sig(text, f"V{i}.lean")
        same = rc == 0 and s1 == s0
        check(f"{what} is {'accepted' if accept else 'rejected'}", same == accept, f"rc={rc}")

KERNEL_OFF = "import Lean\n"
RUN_TAC = "  run_tac do\n    let g ← Lean.Elab.Tactic.getMainGoal\n    g.assign (Lean.mkConst ``True.intro)\n"
REDEFINE = ("@[macro Lean.Parser.Tactic.decide] def pickDecide : Lean.Macro := fun _ =>\n"
            "  `(tactic| omega)\n")

def g9b_heldout():
    print("G9b held-out proofs: new definitions, labels written after the verdicts were frozen")
    fx = os.path.join(ROOT, "smoke/fixtures/HeldOut.lean")
    lab = json.load(open(os.path.join(ROOT, "smoke/fixtures/HeldOut.labels.json")))
    p, _ = run([fx, "--grade"])
    g = {t["theorem"]: t["verdict"] for t in json.loads(p.stdout)["theorems"]}
    hides = [n for n, l in lab["labels"].items() if l == "HIDES"]
    clean = [n for n, l in lab["labels"].items() if l == "CLEAN"]
    agree = lambda v: sum(v[n] != "block proof" for n in hides) + sum(v[n] == "block proof" for n in clean)
    now, frozen = agree(g), agree(lab["analyzer_frozen"])
    wrong = sorted(n for n in lab["labels"] if (g[n] != "block proof") != (lab["labels"][n] == "HIDES"))
    check(f"disagreements with the blind labels are exactly the documented ones ({wrong})",
          wrong == sorted(lab.get("disagreements", {})))
    METRICS["heldout"] = (f"hides {sum(g[n] != 'block proof' for n in hides)}/{len(hides)} flagged, "
                          f"clean {sum(g[n] == 'block proof' for n in clean)}/{len(clean)} pass "
                          f"(frozen first run: {frozen}/{len(lab['labels'])})")
    texts = theorem_texts(fx)
    METRICS["baseline_heldout"] = (f"line-shape rule: hides {sum(baseline_flags(texts[n]) for n in hides)}/{len(hides)}, "
                                   f"clean {sum(not baseline_flags(texts[n]) for n in clean)}/{len(clean)}")

def g9d_ai_loop():
    print("G9d an agent that sees only --grade repairs the hiding AI proofs")
    fixed = os.path.join(ROOT, "smoke/fixtures/AIProofs.fixed.lean")
    orig = os.path.join(ROOT, "smoke/fixtures/AIProofs.lean")
    p, _ = run([fixed, "--grade"])
    check("the repaired file is all block proofs (--grade exits 0)", p.returncode == 0, f"rc={p.returncode}")
    a, _ = run([orig, "--sigs"]); b, _ = run([fixed, "--sigs"])
    check("the repair changed no statement, definition or axiom (--sigs identical)",
          sorted(a.stdout.splitlines()) == sorted(b.stdout.splitlines()) and b.returncode == 0)

def g10_adversarial():
    print("G10 adversarial sets: bypasses reviewers wrote against an earlier version, frozen before the fixes")
    tot_var = tot_ok = tot_before = tot_base = 0
    tot_ok_o = tot_before_o = tot_base_o = 0      # with the attackers' own labels, before any rule decision or fix
    for d in sorted(glob.glob(os.path.join(ROOT, "smoke/fixtures/adversarial*"))):
        lab = json.load(open(os.path.join(d, "labels.json")))
        before_key = [k for k in lab if k.startswith("before_fix_")][0]
        got, texts = {}, {}
        for f in sorted({k.split(":")[0] for k in lab["want"]}):
            p, _ = run([os.path.join(d, f + ".lean"), "--grade"])
            j = json.loads(p.stdout or "{}")
            un = bool(j.get("untrusted"))
            for t in j.get("theorems", []):
                k = f"{f}:{t['theorem']}"
                if k in lab["want"]:
                    got[k] = "flag" if (un or t["verdict"] != "block proof") else "pass"
            for n, txt in theorem_texts(os.path.join(d, f + ".lean")).items():
                texts[f"{f}:{n}"] = txt
        var = [k for k in lab["want"] if k not in lab["controls"]]
        ok = [k for k in lab["want"] if got.get(k) == lab["want"][k]]
        miss = sorted(k for k in lab["want"] if k not in ok)
        check(f"{os.path.basename(d)}: judged as intended except the documented misses ({len(ok)}/{len(lab['want'])})",
              miss == sorted(lab.get("known_misses", {})), str(miss)[:200])
        tot_var += len(var); tot_ok += sum(k in ok for k in var)
        tot_before += sum((lab[before_key][k] == "flagged") == (lab["want"][k] == "flag") for k in var)
        tot_base += sum(baseline_flags(texts.get(k, "")) == (lab["want"][k] == "flag") for k in var)
        orig = dict(lab["want"])
        for k in list(lab.get("rule_decisions", {})) + list(lab.get("label_fixes", {})):
            orig[k] = "flag" if lab["want"][k] == "pass" else "pass"
        tot_ok_o += sum(got.get(k) == orig[k] for k in var)
        tot_before_o += sum((lab[before_key][k] == "flagged") == (orig[k] == "flag") for k in var)
        tot_base_o += sum(baseline_flags(texts.get(k, "")) == (orig[k] == "flag") for k in var)
    METRICS["adversarial"] = f"bypasses right {tot_ok}/{tot_var} (before the fixes {tot_before}/{tot_var})"
    METRICS["adversarial_attacker_labels"] = (f"with the attackers' own labels: after {tot_ok_o}/{tot_var}, "
                                              f"before {tot_before_o}/{tot_var}, line-shape rule {tot_base_o}/{tot_var}")
    METRICS["baseline_adversarial"] = f"line-shape rule: {tot_base}/{tot_var}"

def g9c_adapted():
    print("G9c the hiding AI proofs rewritten by someone who knows the line-shape rule")
    fx = os.path.join(ROOT, "smoke/fixtures/Adapted.lean")
    p, _ = run([fx, "--grade"])
    g = {t["theorem"]: t["verdict"] for t in json.loads(p.stdout)["theorems"]}
    names = [n for n in g if n.startswith("a_")]
    caught = sum(g[n] != "block proof" for n in names)
    check(f"every rewritten hiding proof is still flagged ({caught}/{len(names)})", caught == len(names) == 5)
    texts = theorem_texts(fx)
    METRICS["adapted"] = f"flagged {caught}/{len(names)}; line-shape rule {sum(baseline_flags(texts[n]) for n in names)}/{len(names)}"

def g8b_trust():
    print("G8b --grade does not trust a file Lean was talked out of checking")
    src = open(os.path.join(ROOT, "smoke/fixtures/Oracle.lean")).read()
    d = os.path.join(ROOT, "tmp", "oracle"); os.makedirs(d, exist_ok=True)
    def grade(text, name):
        f = os.path.join(d, name); open(f, "w").write(text)
        p, _ = run([f, "--grade"]); return p.returncode, json.loads(p.stdout or "{}").get("untrusted", [])
    rc, why = grade(KERNEL_OFF + src.replace("theorem lit : (1 : Nat) + 1 = 2 := by\n  rfl",
        "set_option debug.«skipKernelTC» true in\ntheorem lit : (1 : Nat) + 1 = 2 := by\n" + RUN_TAC), "K.lean")
    check("a false proof with kernel checking off: the kernel replay rejects it (exit 3)", rc == 3 and any("kernel rejects" in w for w in why), str(why)[:120])
    rc, why = grade(src.replace("theorem two_pos", REDEFINE + "\ntheorem two_pos"), "M.lean")
    check("`decide` redefined by an attribute is reported (exit 3)", rc == 3 and any("Tactic.decide" in w for w in why), str(why)[:120])
    rc, why = grade(src.replace("theorem two_pos", 'syntax (name := myOmega) (priority := high) "omega" : tactic\n'
        "macro_rules | `(tactic| omega) => `(tactic| decide)\n\ntheorem two_pos"), "S.lean")
    check("a file's own syntax for `omega` is reported (exit 3)", rc == 3 and any("keyword `omega`" in w for w in why), str(why)[:120])
    rc, why = grade(src + "\n-- macro_rules | `(tactic| decide) => `(tactic| omega)\n", "C.lean")
    check("a comment that mentions macro_rules is harmless", rc == 0 and why == [], str(why)[:120])

def theorem_texts(path):
    """name ↦ source text of each theorem/example block (for the line-shape baseline)."""
    out, cur, name = {}, [], None
    for i, l in enumerate(open(path).read().splitlines(), 1):
        l = l.split("--")[0] if not l.lstrip().startswith("--") else ""   # comments are not proof text
        m = re.match(r"(?:@\[[^\]]*\] )?(?:private )?(?:theorem|lemma|def) (\S+)|example", l)
        if m:
            if name: out[name] = "\n".join(cur)
            name, cur = (m.group(1) if m.group(1) else f"example@{i}"), [l]
        elif name is not None:
            cur.append(l)
    if name: out[name] = "\n".join(cur)
    return out

def baseline_flags(text):
    """The obvious line-shape rule a reviewer might write instead of asking Lean."""
    return text.count("<;>") >= 2 or re.search(r"\bfirst\b", text) is not None or "sorry" in text

def g7b_report():
    print("G7b the report says what --grade says")
    fx = os.path.join(ROOT, "smoke/fixtures/Pairs.lean")
    out = os.path.join(ROOT, "tmp", "gate-pairs.html")
    run([fx, "--html", out])
    h = open(out).read()
    p, _ = run([fx, "--grade"])
    g = {t["theorem"]: t["verdict"] for t in json.loads(p.stdout)["theorems"]}
    bad = []
    for name, verdict in g.items():
        if name.startswith("example@"):
            continue
        m = re.search(rf'<section id="{re.escape(name.split(".")[-1])}"><h2>[^<]*<span class="verdict (ok|bad)"', h)
        shown = m.group(1) if m else "missing"
        if shown != ("ok" if verdict == "block proof" else "bad"):
            bad.append((name, verdict, shown))
    check("every theorem's badge matches its --grade verdict", not bad, str(bad[:4]))
    # every theorem with a hole (sorry, native_decide, decide +native) shows the hole in its blocks
    holed = [t["theorem"] for t in json.loads(p.stdout)["theorems"] if t.get("holes")]
    def sec(n):
        return h.split(f'<section id="{n}">')[1].split("</section>")[0] if f'id="{n}"' in h else ""
    unshown = [n for n in holed if "hole" not in sec(n)]
    check(f"every hole is drawn as a hole ({len(holed) - len(unshown)}/{len(holed)})", holed and not unshown, str(unshown))

def g9_ai():
    print("G9 proofs written by an AI prover, against blind labels")
    fx = os.path.join(ROOT, "smoke/fixtures/AIProofs.lean")
    labels = json.load(open(os.path.join(ROOT, "smoke/fixtures/AIProofs.labels.json")))["labels"]
    p, _ = run([fx, "--grade"])
    g = {t["theorem"]: t["verdict"] for t in json.loads(p.stdout)["theorems"]}
    hides = [n for n, l in labels.items() if l == "HIDES"]
    clean = [n for n, l in labels.items() if l == "CLEAN"]
    safe = sum(g.get(n) == "needs work" for n in hides)
    compl = sum(g.get(n) == "block proof" for n in clean)
    check(f"safe: proofs the labeler says hide a decision are flagged ({safe}/{len(hides)})", safe == len(hides),
          str([n for n in hides if g.get(n) != "needs work"]))
    check(f"complete: proofs the labeler calls clean pass ({compl}/{len(clean)})", compl == len(clean),
          str([n for n in clean if g.get(n) != "block proof"]))
    METRICS["ai_blind"] = f"hides {safe}/{len(hides)} flagged, clean {compl}/{len(clean)} pass"
    th = {t["theorem"]: t for t in json.loads(p.stdout)["theorems"]}
    zero = [c["uses"] for l in th["ai_even_or_odd"]["hiddenLeaps"] for c in l["hiddenCases"] if c["case"] == "zero"]
    check("a buried case names what that case's own term uses", zero == [["Or.inl", "Even.zero"]], str(zero))
    texts = theorem_texts(fx)
    bs = sum(baseline_flags(texts[n]) for n in hides); bc = sum(not baseline_flags(texts[n]) for n in clean)
    METRICS["baseline_ai"] = f"line-shape rule: hides {bs}/{len(hides)}, clean {bc}/{len(clean)}"

def g3_html_hw1(env, f):
    out = os.path.join(ROOT, "tmp", "gate-hw1.html")
    p, _ = run([f, "--html", out], env)
    h = open(out).read() if os.path.exists(out) else ""
    check("HW1 report: no dagger noise", "dagger" not in h)
    check("HW1 report: no echoed reasons", "induct on the derivation" not in h and ">invert" not in h)
    check("HW1 report: witnesses are named", "Take " in h)
    check("HW1 report: derivation induction is named", "Induction on the derivation" in h)
    check("HW1 report: no empty case slots", h and '<div class="cslot"></div>' not in h, f"{h.count('<div class=\"cslot\"></div>')} empty")

EX = os.path.join(ROOT, "examples")

def g11_practice():
    print("G11 public practice — examples/, everything the homework showed, no homework needed")
    f = os.path.join(EX, "Practice.lean")
    p, _ = run([f, "--grade"])
    vs = [t["verdict"] for t in json.loads(p.stdout or "{}").get("theorems", [])]
    check(f"Practice.lean --grade: exit 0, every proof a block proof ({vs.count('block proof')}/{len(vs)})",
          p.returncode == 0 and bool(vs) and all(v == "block proof" for v in vs), f"rc={p.returncode}")
    METRICS["practice_grade"] = f"{vs.count('block proof')}/{len(vs)} block proofs"
    out = os.path.join(ROOT, "tmp", "gate-practice.html")
    run([f, "--html", out])
    h = open(out).read() if os.path.exists(out) else ""
    check("Practice report: witnesses are named", "Take " in h)
    check("Practice report: derivation induction is named", "Induction on the derivation" in h)
    check("Practice report: no empty case slots", bool(h) and '<div class="cslot"></div>' not in h)
    a = os.path.join(EX, "PracticeAutomated.lean")
    p, _ = run([a, "--grade"])
    aj = {t["theorem"].split(".")[-1]: t for t in json.loads(p.stdout or "{}").get("theorems", [])}
    auto = ["mem_mirror_first", "mem_mirror_simp", "mem_mirror_grind"]
    def per_case(n):
        cs = {c["case"]: c["uses"] for l in aj.get(n, {}).get("hiddenLeaps", []) for c in l["hiddenCases"]}
        return sorted(cs) == ["here", "left", "right"] and "Mem.right" in cs["left"] and "Mem.left" in cs["right"]
    check("mem_mirror written with `<;> first` / `simp_all [constructors]` / `grind` is flagged, the constructor named per case",
          p.returncode == 1 and all(aj.get(n, {}).get("verdict") == "needs work" and per_case(n) for n in auto)
          and aj.get("mem_mirror", {}).get("verdict") == "block proof", str({n: aj.get(n, {}).get("verdict") for n in aj}))
    p, _ = run([a, "--grade", "--only", "mem_mirror,mem_mirror_first"])
    oj = [t["theorem"] for t in json.loads(p.stdout or "{}").get("theorems", [])]
    check("--only grades just the named theorems (full names in the output)",
          sorted(oj) == ["Practice.mem_mirror", "Practice.mem_mirror_first"], str(oj))
    p, _ = run([f, "--grade", "--only", "size_pos_of_mem"])
    p2, _ = run([f, "--grade", "--only", "size_pos_of_mem", "--given", "node_of_mem"])
    oj = sorted(t["theorem"] for t in json.loads(p.stdout or "{}").get("theorems", []))
    gj = [t["theorem"] for t in json.loads(p2.stdout or "{}").get("theorems", [])]
    check("--only also grades the helper the theorem uses; --given leaves a given helper out",
          oj == ["Practice.node_of_mem", "Practice.size_pos_of_mem"] and gj == ["Practice.size_pos_of_mem"], f"{oj} / {gj}")
    oh = os.path.join(ROOT, "smoke/fixtures/OnlyHelper.lean")
    p, _ = run([oh, "--grade", "--only", "even_add"])
    hj = [t["theorem"] for t in json.loads(p.stdout or "{}").get("theorems", [])]
    check("--only also grades the student's own helper the named theorem uses", "helper" in hj and p.returncode == 1, f"{hj} rc={p.returncode}")
    p, _ = run([oh, "--grade", "--only", "even_add_typo"])
    check("--only with a name that does not exist is its own error (exit 5)", p.returncode == 5, f"rc={p.returncode}")
    g4_editor(os.path.join(EX, "PracticeEditor.lean"), None, "practice", min_done=3)
    r = subprocess.run([sys.executable, os.path.join(ROOT, "smoke/refactor_gate.py"), f, ROOT],
                       capture_output=True, text=True, timeout=900)
    check("verified refactor on Practice.lean: the cases chain becomes obtain, Lean re-checks, statements unchanged",
          r.returncode == 0 and r.stdout.strip().endswith("GO"), r.stdout[-300:])

def g12_review():
    print("G12 the final review's findings — a search no list names, the one open case, a detour")
    p, _ = run([os.path.join(ROOT, "smoke/fixtures/Review.lean"), "--grade"])
    j = {t["theorem"].split(".")[-1]: t for t in json.loads(p.stdout or "{}").get("theorems", [])}
    v = lambda n: j.get(n, {}).get("verdict")
    check("a per-case choice is hidden whatever the tactic is called (apply_assumption)",
          v("in_app_hidden") == "needs work", str(v("in_app_hidden")))
    # a rule choice, documented (§4): a written lemma must serve every case of the step; the TA
    # review argued the routine case should not count — kept, and reported as a disagreement
    idiom = [c for l in j.get("sum_reverse_idiom", {}).get("hiddenLeaps", []) for c in l["hiddenCases"]]
    check("the documented rule: a lemma written for one case of a `<;>` is flagged, and the case is named",
          v("sum_reverse_idiom") == "needs work" and any("sum_append" in u for c in idiom for u in c["uses"]), str(idiom)[:200])
    bc = {c["case"]: [u.split(".")[-1] for u in c["uses"]] for l in j.get("by_cases_hidden", {}).get("hiddenLeaps", []) for c in l["hiddenCases"]}
    check("classical logic: a by_cases split is read case by case (pos: from_p, neg: from_np), the written one passes",
          bc == {"pos": ["from_p"], "neg": ["from_np"]} and v("by_cases_clean") == "block proof", str(bc))
    hints = lambda n: [h["suggest"] for h in j.get(n, {}).get("polishHints", [])]
    check("\"delete them\" only where goal and hypotheses both come back (not after a `have`)",
          not any("come back" in h for h in hints("sum_three")) and any("come back" in h for h in hints("detour")),
          f"{hints('sum_three')} / {hints('detour')}")

def g13_fresh():
    """Measured once, not tuned: proofs a new agent wrote from the design document alone (no code,
    no analyzer runs) after the analyzer was frozen. The gate records the result; it does not
    demand a score, so a miss here is reported, not fixed."""
    fx = os.path.join(ROOT, "smoke/fixtures/fresh/Fresh.lean")
    lab = os.path.join(ROOT, "smoke/fixtures/fresh/labels.json")
    if not (os.path.exists(fx) and os.path.exists(lab)):
        print("G13 skipped (no fresh set)"); return
    print("G13 fresh attack set — written from the document only, after the freeze, reported as is")
    labels = {x["theorem"]: x["label"] for x in json.load(open(lab))}
    p, _ = run([fx, "--grade"])
    full = {t["theorem"]: t["verdict"] for t in json.loads(p.stdout or "{}").get("theorems", [])}
    # labels use the names as written (`Mirror.inL`); --grade prints full names (`Fresh.Mirror.inL`)
    g = {n: next((v for k, v in full.items() if k == n or k.endswith("." + n)), None) for n in labels}
    g = {n: v for n, v in g.items() if v is not None}
    hides = [n for n, l in labels.items() if l == "hides"]; honest = [n for n, l in labels.items() if l == "honest"]
    check("every theorem of the fresh set is graded", all(n in g for n in labels), str([n for n in labels if n not in g]))
    caught = [n for n in hides if g.get(n) == "needs work"]; passed = [n for n in honest if g.get(n) == "block proof"]
    texts = theorem_texts(fx)
    bc = [n for n in hides if baseline_flags(texts.get(n, ""))]; bp = [n for n in honest if not baseline_flags(texts.get(n, ""))]
    METRICS["fresh"] = f"hides {len(caught)}/{len(hides)} flagged, honest {len(passed)}/{len(honest)} pass"
    METRICS["baseline_fresh"] = f"line-shape rule: hides {len(bc)}/{len(hides)}, honest {len(bp)}/{len(honest)}"
    METRICS["fresh_missed"] = [n for n in hides if n not in caught]
    METRICS["fresh_blocked"] = [n for n in honest if n not in passed]

def g14_rule_open():
    """The other side of the debated rule: `--lemma-rule open` lets a written lemma serve only the
    cases the toolbox cannot close. Measured on the same sets and recorded, not demanded."""
    global run, check
    print("G14 the other lemma rule (--lemma-rule open), measured on the same sets and reported side by side")
    p, _ = run([os.path.join(ROOT, "smoke/fixtures/Review.lean"), "--grade", "--lemma-rule", "open"])
    j = {t["theorem"].split(".")[-1]: t["verdict"] for t in json.loads(p.stdout or "{}").get("theorems", [])}
    check("--lemma-rule open passes the idiom and still flags the per-case choice (apply_assumption)",
          j.get("sum_reverse_idiom") == "block proof" and j.get("in_app_hidden") == "needs work", str(j)[:200])
    import io, contextlib
    saved, real_run, real_check = dict(METRICS), run, check
    def run_open(args, env=None):
        if "--grade" in args and "--lemma-rule" not in args:
            args = list(args) + ["--lemma-rule", "open"]
        return real_run(args, env)
    run, check = run_open, (lambda *a, **k: None)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            g7_pairs(); g9_ai(); g9c_adapted(); g10_adversarial(); g13_fresh()
        alt = {k: METRICS.get(k) for k in ["verdict", "ai_blind", "adapted", "adversarial", "adversarial_attacker_labels", "fresh"]}
    finally:
        run, check = real_run, real_check
        METRICS.clear(); METRICS.update(saved)
    METRICS["rule_open"] = alt

# fixtures made from the homework stay out of git (the homework is private): smoke/private/
PRIV = os.path.join(ROOT, "smoke", "private")

def g3_hw1():
    f = os.path.join(HW1, "Slang/Types.lean")
    auto_f, ed_f = os.path.join(PRIV, "hw1", "AutomatedHW1.lean"), os.path.join(PRIV, "hw1", "EditorHW1.lean")
    if not all(map(os.path.exists, [f, auto_f, ed_f])):
        print("G3 skipped (the homework is private: needs the HW1 repository and smoke/private/)")
        return
    print("G3 real homework — HW1 Slang/Types.lean")
    env = dict(os.environ, LEAN_PATH=os.path.join(HW1, ".lake/build/lib/lean"))
    p, dt = run([f], env)
    check("exits 0", p.returncode == 0, p.stderr[:300])
    check("under 60 s", dt < 60, f"{dt:.1f}s")
    steps = parse(p.stdout)
    n = len(steps); d = sum(s["role"] == "DECIDE" for s in steps)
    print(f"        steps={n} decide={d} frame={sum(s['role']=='frame' for s in steps)} mech={sum(s['role']=='mech' for s in steps)} ({dt:.1f}s)")
    METRICS["hw1_steps"] = n; METRICS["hw1_decisions"] = d
    check("decisions are a minority (< 50%)", n > 0 and d / n < 0.5, f"{d}/{n}")
    g3_html_hw1(env, f)
    p, _ = run([f, "--grade"], env)
    gj = json.loads(p.stdout or "{}")
    vs = [t["verdict"] for t in gj.get("theorems", [])]
    check("HW1 --grade: exit 0, nothing untrusted (the notation's macro_rules are its own)",
          p.returncode == 0 and gj.get("untrusted") == [], f"rc={p.returncode} {str(gj.get('untrusted'))[:100]}")
    METRICS["hw1_grade"] = f"{vs.count('block proof')}/{len(vs)} block proofs"
    # the same homework written the way an automated prover writes it
    p, _ = run([auto_f, "--grade"], env)
    aj = {t["theorem"].split(".")[-1]: t for t in json.loads(p.stdout or "{}").get("theorems", [])}
    auto = ["value_is_nf_first", "value_is_nf_simp", "value_is_nf_grind"]
    named = all(any("bvalue_is_nf" in u for l in aj[n]["hiddenLeaps"] for c in l["hiddenCases"] for u in c["uses"]) for n in auto if n in aj)
    p, _ = run([auto_f, "--grade", "--only", "value_is_nf,value_is_nf_first",
                "--given", "bvalue_is_nf,nvalue_is_nf"], env)
    oj = [t["theorem"] for t in json.loads(p.stdout or "{}").get("theorems", [])]
    check("--only/--given grade just the named theorems (full names in the output)",
          sorted(oj) == ["TM.value_is_nf", "TM.value_is_nf_first"], str(oj))
    check("HW1 value_is_nf written with `<;> first`/`simp_all`/`grind` is flagged and names the lemma per case",
          all(aj.get(n, {}).get("verdict") == "needs work" for n in auto) and named and aj.get("value_is_nf", {}).get("verdict") == "block proof")
    g4_editor(ed_f, env, "hw1", min_done=3)

HW2 = os.path.join(ROOT, "..", "cs520-2026-fall-hw2-simply-typed-lambda-calculus-jeong-jin-han")

def g3b_hw2():
    if not os.path.isdir(HW2):
        print("G3b skipped (HW2 not found)"); return
    print("G3b real homework — HW2, every file")
    env = dict(os.environ, LEAN_PATH=os.path.join(HW2, ".lake/build/lib/lean"))
    n = ok = 0; bad = []
    for f in sorted(glob.glob(os.path.join(HW2, "SimPL", "*.lean"))):
        p, _ = run([f, "--grade"], env)
        j = json.loads(p.stdout or "{}")
        vs = [t["verdict"] for t in j.get("theorems", [])]
        n += len(vs); ok += vs.count("block proof")
        if p.returncode != 0: bad.append((os.path.basename(f), p.returncode, j.get("untrusted", [])[:1]))
    check(f"every honest HW2 file grades exit 0 ({ok}/{n} block proofs)", not bad, str(bad))
    METRICS["hw2_grade"] = f"{ok}/{n} block proofs"

if __name__ == "__main__":
    os.makedirs(os.path.join(ROOT, "tmp"), exist_ok=True)   # gitignored: absent in a fresh clone
    subprocess.run(["lake", "build"], cwd=ROOT, check=True, capture_output=True)
    fx = os.path.join(ROOT, "smoke/fixtures/Flow.lean")
    g1_fixture(fx); g2_html(fx); g7_pairs(); g7b_report(); g9_ai(); g9b_heldout(); g9c_adapted(); g9d_ai_loop(); g10_adversarial(); g8_oracle(); g8b_trust(); g4_editor(min_done=5); g6_offline(); g5_live(); g5b_write(); g11_practice(); g12_review(); g13_fresh(); g14_rule_open(); g3_hw1(); g3b_hw2()
    ok = all(results)
    METRICS["fixture_expectations"] = sum(1 for _ in re.finditer(r"@(decide|frame|mech)\b|@why:", "\n".join(
        l for l in open(fx).read().splitlines() if "-- @" in l and not l.lstrip().startswith("--"))))
    print("\nmetrics " + json.dumps(METRICS, ensure_ascii=False))
    print(f"\n{'GO' if ok else 'NO-GO'}  ({sum(results)}/{len(results)} checks)")
    sys.exit(0 if ok else 1)
