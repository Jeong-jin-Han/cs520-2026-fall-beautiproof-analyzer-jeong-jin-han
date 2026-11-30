#!/usr/bin/env bash
# One-shot demo: build, gates, reports, verified refactor, index page.
#   bash smoke/demo.sh            → tmp/demo/index.html, and the public pages copied to docs/demo/
# The homework is private: pages made from it go to tmp/demo/private/ and are never copied.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CS="$(cd "$ROOT/.." && pwd)"
OUT="$ROOT/tmp/demo"; PRIV="$OUT/private"; mkdir -p "$OUT" "$PRIV"
rm -f "$OUT"/*.html "$OUT"/*.json "$OUT"/*.txt   # pages from an earlier run must not be published again
cd "$ROOT"

echo "[1/5] build"
lake build >/dev/null
HW1="$CS/cs520-2026-fall-hw1-slang-jeong-jin-han"
HW4="$CS/cs520-2026-fall-hw4-simplus-jeong-jin-han"
TC=tmp/tc-4.34.1   # HW4 uses a newer Lean: a second build, only when HW4 is here
if [ -d "$HW4" ]; then
  mkdir -p $TC/BeautiProof $TC/editor && cp Main.lean lakefile.toml $TC/ && cp BeautiProof/*.lean $TC/BeautiProof/ && cp editor/editor.html $TC/editor/
  echo 'leanprover/lean4:v4.34.1' > $TC/lean-toolchain
  (cd $TC && lake build >/dev/null)
fi

echo "[2/5] smoke gate"
python3 smoke/gate.py > "$OUT/gate.txt" 2>&1 && GATE=GO || GATE=NO-GO
tail -1 "$OUT/gate.txt"

echo "[3/5] reports"
report() {  # name project file toolchain-dir [out-dir]
  local name=$1 proj=$2 file=$3 dir=$4 out=${5:-$OUT}
  (cd "$dir" && LEAN_PATH="$proj/.lake/build/lib/lean" "$dir/.lake/build/bin/beautiproof" "$file" --html "$out/$name.html" >/dev/null)
  echo "  $name"
}
report pairs "$ROOT" "$ROOT/smoke/fixtures/Pairs.lean" "$ROOT"
report fixture "$ROOT" "$ROOT/smoke/fixtures/Flow.lean" "$ROOT"
report practice "$ROOT" "$ROOT/examples/Practice.lean" "$ROOT"
[ -d "$HW1" ] && report hw1-types "$HW1" "$HW1/Slang/Types.lean" "$ROOT" "$PRIV"
[ -d "$HW4" ] && report hw4-sub "$HW4" "$HW4/SimPLUS/Sub.lean" "$ROOT/$TC" "$PRIV"

echo "[3b] block editor"
(cd "$ROOT" && "$ROOT/.lake/build/bin/beautiproof" "$ROOT/smoke/fixtures/Editor.lean" --editor "$OUT/editor-fixture.html" >/dev/null) && echo "  editor-fixture"
(cd "$ROOT" && "$ROOT/.lake/build/bin/beautiproof" "$ROOT/examples/PracticeEditor.lean" --editor "$OUT/editor-practice.html" >/dev/null) && echo "  editor-practice"
[ -d "$HW1" ] && [ -f "$ROOT/smoke/private/hw1/EditorHW1.lean" ] && (cd "$ROOT" && LEAN_PATH="$HW1/.lake/build/lib/lean" "$ROOT/.lake/build/bin/beautiproof" "$ROOT/smoke/private/hw1/EditorHW1.lean" --editor "$PRIV/editor-hw1.html" >/dev/null) && echo "  editor-hw1 (private)"

echo "[4/5] verified refactor"
python3 smoke/refactor_gate.py "$ROOT/examples/Practice.lean" "$ROOT" > "$OUT/refactor.txt" 2>&1 && REF=GO || REF=NO-GO
(cd "$ROOT" && diff -u examples/Practice.lean tmp/refactor/Practice.lean) > "$OUT/refactor-diff.txt" || true
tail -1 "$OUT/refactor.txt"
if [ -d "$HW4" ]; then   # the numbers in the design doc's §6; private
  python3 smoke/refactor_gate.py "$HW4/SimPLUS/Sub.lean" "$HW4" > "$PRIV/refactor-hw4.txt" 2>&1 || true
  diff -u "$HW4/SimPLUS/Sub.lean" "$ROOT/tmp/refactor/Sub.lean" > "$PRIV/refactor-hw4-diff.txt" || true
  echo "  HW4 (private): $(tail -1 "$PRIV/refactor-hw4.txt")"
fi

echo "[5/5] index"
python3 "$ROOT/smoke/figure.py" "$OUT/pairs.html" >/dev/null && echo "  docs/img/pair.png rebuilt from the current report"
cp "$ROOT/docs/img/pair.png" "$OUT/pair.png"
cp "$ROOT/docs/demo/demo.mp4" "$OUT/demo.mp4" 2>/dev/null || true   # recorded by smoke/video.mjs
"$ROOT/.lake/build/bin/beautiproof" "$ROOT/smoke/fixtures/Pairs.lean" --grade > "$OUT/pairs-grade.json" 2>/dev/null || true
mkdir -p "$ROOT/docs/demo"
python3 - "$OUT" "$GATE" "$REF" <<'PY'
import json, os, sys, html
out, gate, ref = sys.argv[1:4]
rows = []
for name, label in [("pairs", "contrast pairs (Pairs.lean)"), ("fixture", "examples (Flow.lean)"), ("practice", "practice file (examples/Practice.lean)")]:
    p = os.path.join(out, name + ".html.json")
    if not os.path.exists(p): continue
    j = json.load(open(p)); n = max(j["steps"], 1)
    rows.append(f"<tr><td><a href='{name}.html'>{label}</a></td><td>{j['blockProofs']}/{j['theorems']}</td>"
                f"<td>{j['hiddenDecisions']}</td><td>{j['steps']}</td><td><b>{j['decide']}</b> ({100*j['decide']//n}%)</td>"
                f"<td>{100*j['mech']//n}%</td><td>{j['obtainHints']}</td></tr>")
r = open(os.path.join(out, "refactor.txt")).read() if os.path.exists(os.path.join(out, "refactor.txt")) else ""
try:
    gj = json.load(open(os.path.join(out, "pairs-grade.json")))
    t = next(t for t in gj["theorems"] if t["theorem"] == "even_add_messy")
    grade_line = html.escape(json.dumps({"theorem": t["theorem"], "verdict": t["verdict"],
        "hiddenLeaps": [{"line": t["hiddenLeaps"][0]["line"], "hiddenCases": t["hiddenLeaps"][0]["hiddenCases"]}]},
        ensure_ascii=False))
except Exception:
    grade_line = ""
gt = open(os.path.join(out, "gate.txt")).read() if os.path.exists(os.path.join(out, "gate.txt")) else ""
ml = next((l for l in gt.splitlines() if l.startswith("metrics ")), "metrics {}")
try:
    mj = json.loads(ml[len("metrics "):])
    metrics_line = "; ".join(f"{k}: {mj[k]}" for k in ["verdict", "ai_blind", "heldout", "adapted", "adversarial", "baseline_ai", "baseline_heldout", "baseline_pairs", "baseline_adversarial"] if k in mj)
except Exception:
    metrics_line = ""
d1 = next((l for l in r.splitlines() if l.startswith("D1")), "")
lines = next((l.strip() for l in r.splitlines() if l.strip().startswith("lines")), "").split("(")[0]
checks = "".join(f"<li>{html.escape(l.strip())}</li>" for l in r.splitlines() if l.strip().startswith(("PASS", "FAIL")))
tmpl = "".join(f"<li><code>{html.escape(l.strip())}</code></li>" for l in r.split("D2")[1].split("Lean check")[0].splitlines()[1:] if l.strip()) if "D2" in r else ""
page = f"""<!doctype html><html><head><meta charset="utf-8"><title>BeautiProof demo</title><style>
body{{font:15px/1.55 system-ui,sans-serif;max-width:52rem;margin:2rem auto;padding:0 1rem;color:#1d1d1f}}
h1{{font-size:1.4rem;margin-bottom:.2rem}} .sub{{color:#555;margin-top:0}} table{{border-collapse:collapse;width:100%;margin:.8rem 0}}
td,th{{padding:.35rem .6rem;border-bottom:1px solid #eee;text-align:left}} th{{font-weight:500;color:#666;font-size:.9em}}
.go{{color:#15803d;font-weight:600}} .no{{color:#b91c1c;font-weight:600}} code{{font-size:.88em}} ul{{margin:.3rem 0}}
.card{{border:1px solid #e5e5e5;border-radius:8px;padding:.8rem 1rem;margin:1rem 0}}</style></head><body>
<h1>BeautiProof</h1><p class="sub">The kernel checks that a proof is correct. We check that a person can follow it:
a proof is beautiful when it already is its block proof — every decision shows, only routine work is left to automation.</p>
<video src="demo.mp4" controls muted playsinline preload="metadata" style="width:100%;border:1px solid #e5e5e5;border-radius:8px"></video>
<p class="sub">Demo (88 s): <code>--grade</code> → block report → live editor (Lean answers) → into the file · <a href="https://drive.google.com/file/d/1iq5hKjr_geWTnChcB4H1P1RzRSB7UnMB/view">watch online</a></p>
<img src="pair.png" style="max-width:100%;border:1px solid #e5e5e5;border-radius:8px">
<pre style="background:#f6f6f6;padding:.5rem .7rem;border-radius:6px;font-size:.82em;overflow-x:auto">$ beautiproof Pairs.lean --grade      # exit 1: something is hidden
{grade_line}</pre>
<p>smoke gate: <span class="{'go' if gate=='GO' else 'no'}">{gate}</span> · {html.escape(metrics_line)} · <a href="gate.txt">log</a></p>
<table><tr><th>proof file</th><th>block proofs</th><th>hidden decisions</th><th>steps</th><th>decisions shown</th><th>routine</th><th>💡 hints</th></tr>{''.join(rows)}</table>
<div class="card"><b>Block editor</b> — drag the suggested blocks; Lean is generated and every ★ path is kernel-checked by the gate<br>
<a href="editor-fixture.html">examples</a> · <a href="editor-practice.html">practice goals</a> · <a href="editor-practice.html#play">practice, ★ followed</a></div>
<div class="card"><b>Verified refactor</b> — examples/Practice.lean · <span class="{'go' if ref=='GO' else 'no'}">{ref}</span><br>
{html.escape(d1)} · {html.escape(lines)} · <a href="refactor-diff.txt">diff</a><ul>{checks}</ul>
<b>Repeated templates</b> (candidates to register as a tactic)<ul>{tmpl}</ul></div>
</body></html>"""
open(os.path.join(out, "index.html"), "w").write(page)
print("  " + os.path.join(out, "index.html"))
PY
# a copy that is committed, so the pages can be seen without the homework repositories
for f in index.html pairs.html fixture.html practice.html editor-fixture.html editor-practice.html pair.png gate.txt refactor.txt refactor-diff.txt pairs-grade.json; do
  [ -f "$OUT/$f" ] && cp "$OUT/$f" "$ROOT/docs/demo/"
done
# the pages carry file paths: keep them relative to the repository
python3 - "$ROOT" <<'PY'
import os, sys
root = sys.argv[1]; d = os.path.join(root, "docs", "demo")
for f in os.listdir(d):
    p = os.path.join(d, f)
    if f.endswith((".html", ".txt", ".json")):
        s = open(p, encoding="utf-8").read()
        if root in s: open(p, "w", encoding="utf-8").write(s.replace(root + "/", "").replace(root, "."))
PY
echo "  docs/demo/ updated (public pages only)"
