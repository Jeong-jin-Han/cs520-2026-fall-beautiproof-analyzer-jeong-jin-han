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
python3 "$ROOT/smoke/demo_page.py" "$OUT" "$GATE" "$REF"   # the page and its thumbnails: edit smoke/demo_page.html
# a copy that is committed, so the pages can be seen without the homework repositories
for f in index.html pairs.html fixture.html practice.html editor-fixture.html editor-practice.html pair.png gate.txt refactor.txt refactor-diff.txt pairs-grade.json; do
  [ -f "$OUT/$f" ] && cp "$OUT/$f" "$ROOT/docs/demo/"
done
rm -rf "$ROOT/docs/demo/thumbs" && cp -r "$OUT/thumbs" "$ROOT/docs/demo/thumbs"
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
