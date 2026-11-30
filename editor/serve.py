"""Live block editor: the browser asks Lean for the next blocks.

  python3 editor/serve.py File.lean [<project dir>] [--port 8765]
  → open http://localhost:8765

The page is the normal `--editor` page. When a slot is beyond what was explored,
or a witness is typed in, the page posts the Lean it has built so far to /expand.
This server puts that Lean in place of the theorem's `sorry`, runs
`beautiproof --editor` on the result, and returns the new open goals in order.
"""
import json, os, subprocess, sys, tempfile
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
    original = open(src).read().splitlines()
    live_dir = os.path.join(ROOT, "tmp", "live")
    os.makedirs(live_dir, exist_ok=True)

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
            self.send(200, page, "text/html; charset=utf-8")

        def do_POST(self):
            if self.path != "/expand":
                return self.send(404, "{}", "application/json")
            req = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            th = data["theorems"][req["t"]]
            body = req["proof"].split("\n")
            lines = list(original)
            l = lines[th["line"] - 1]
            lines[th["line"] - 1 : th["line"]] = [l[: th["col"]] + body[0].lstrip()] + body[1:]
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
