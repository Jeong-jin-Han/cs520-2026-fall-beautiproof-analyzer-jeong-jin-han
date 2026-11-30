"""The demo page: fill smoke/demo_page.html from the gate's metrics, the reports and the --grade output, and
make its thumbnails (a still of each demo page, a frame of each scene of the demo video).
    python3 smoke/demo_page.py OUT GATE REF [--no-thumbs]     (smoke/demo.sh runs it with OUT = tmp/demo)
A number on the page comes from the gate; a row whose metric cannot be read is left out, never filled in."""
import html, json, os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = "https://github.com/Jeong-jin-Han/cs520-2026-fall-beautiproof-analyzer-jeong-jin-han"
VIDEO_URL = "https://drive.google.com/file/d/1luJcIH0VxaCMWXP3rbVMeXyeQSW85_2D/view"
VIDEO = os.path.join(ROOT, "docs", "demo", "demo.mp4")   # recorded by smoke/video.mjs
# the scenes of the video: label, where the scene starts, a moment that shows it
SCENES = [("Block report", 3.2, 11.0), ("--grade", 13.8, 22.0), ("Block editor", 29.2, 34.4), ("Into the file", 55.0, 80.5)]
DEMOS = [
    ("pairs", "pairs.html", "Contrast pairs",
     "Block report of the contrast pairs (smoke/fixtures/Pairs.lean). Each proof is drawn as blocks; ⚠ hidden marks a case where automation buried a decision."),
    ("practice", "practice.html", "Public examples",
     "Block report of examples/Practice.lean, binary-tree proofs written for this repository. Only the steps where the author chose are shown; routine steps fold."),
    ("fixture", "fixture.html", "Step roles",
     "Block report of smoke/fixtures/Flow.lean, the fixtures that pin the role of every step: decision, frame or routine."),
    ("editor", "editor-practice.html#play", "Block editor",
     "The block editor on examples/PracticeEditor.lean, following the ★ blocks. Lean tried every suggestion before the page was made; "
     "typing a witness in LaTeX and saving into the file need python3 editor/serve.py on your machine."),
    ("editor-fixture", "editor-fixture.html", "Editor on fixtures",
     "The block editor on smoke/fixtures/Editor.lean: pick an empty slot and drag a suggested block into it."),
    ("gate", "gate.txt", "Gate log", None),                  # described from gate.txt
    ("refactor", "refactor-diff.txt", "Verified refactor", None),   # described from refactor.txt
]
REPORTS = [("pairs", "Contrast pairs (Pairs.lean)"), ("fixture", "Step roles (Flow.lean)"), ("practice", "Public examples (Practice.lean)")]

out, gate, ref = sys.argv[1:4]
out = os.path.abspath(out)   # Chrome needs an absolute file:// URL
make_thumbs = "--no-thumbs" not in sys.argv
esc = html.escape
read = lambda name: open(os.path.join(out, name), encoding="utf-8").read() if os.path.exists(os.path.join(out, name)) else ""


def shot(url, path, w=1280, h=800):
    with tempfile.TemporaryDirectory() as prof:   # a fresh profile: works on drives without symlinks
        subprocess.run(["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox", "--hide-scrollbars", f"--user-data-dir={prof}",
                        "--virtual-time-budget=7000", f"--window-size={w},{h}", f"--screenshot={path}", url], capture_output=True, timeout=180)


def thumbs():
    from PIL import Image
    d = os.path.join(out, "thumbs"); os.makedirs(d, exist_ok=True)
    for key, page, _, _ in DEMOS:
        if not os.path.exists(os.path.join(out, page.split("#")[0])): continue
        png = os.path.join(d, key + ".png")
        shot("file://" + os.path.join(out, page), png)
        im = Image.open(png).convert("RGB"); im.thumbnail((344, 216)); im.save(os.path.join(d, key + ".jpg"), quality=84); os.remove(png)
    if os.path.exists(VIDEO):
        for i, (_, _, t) in enumerate(SCENES, 1):
            subprocess.run(["ffmpeg", "-loglevel", "error", "-y", "-ss", str(t), "-i", VIDEO, "-frames:v", "1", "-vf", "scale=344:-1",
                            "-q:v", "4", os.path.join(d, f"scene-{i}.jpg")], check=True)
        subprocess.run(["ffmpeg", "-loglevel", "error", "-y", "-ss", "11", "-i", VIDEO, "-frames:v", "1", "-vf", "scale=1152:-1",
                        "-q:v", "3", os.path.join(d, "poster.jpg")], check=True)


# the gate: its GO line, how many checks need the private homework, and the metrics line
gt = read("gate.txt")
m = re.search(r"^(GO|NO-GO)\s+\((\d+)/(\d+) checks\)", gt, re.M)
total = private = 0; group = ""
for line in gt.splitlines():
    if re.match(r"G\d", line): group = line
    elif re.match(r"\s+(PASS|FAIL)\b", line):
        total += 1; private += bool(re.match(r"G3b? ", group) or "(hw1)" in group)   # G3, G3b and the HW1 editor need the homework
gate_count = f"{m.group(2)}/{m.group(3)} checks" if m else "see the log"
if m and private:
    gate_count += f"; a fresh clone runs {total - private}, since {private} need the private homework"
try:
    mj = json.loads(next(l for l in gt.splitlines() if l.startswith("metrics "))[len("metrics "):])
except Exception:
    mj = {}


def frac(key, word):
    hit = re.search(rf"{word}:?\s+(\d+)/(\d+)", str(mj.get(key, "")))
    return (int(hit.group(1)), int(hit.group(2))) if hit else None


f = lambda p: f"{p[0]}/{p[1]}"
rows = []
def row(label, ours, theirs):
    rows.append(f"<tr><td>{label}</td><td>{ours}</td><td>{theirs}</td></tr>")
try:
    h, c, bh, bc = frac("ai_blind", "hides"), frac("ai_blind", "clean"), frac("baseline_ai", "hides"), frac("baseline_ai", "clean")
    row(f"Natural proofs by an AI prover ({h[1] + c[1]}, blind labels)", f"hides {f(h)}, clean {f(c)}", f"hides {f(bh)}, clean {f(bc)}")
except TypeError: pass
try:
    h, c, bh, bc = frac("heldout", "hides"), frac("heldout", "clean"), frac("baseline_heldout", "hides"), frac("baseline_heldout", "clean")
    first = frac("heldout", "first run")
    row(f"Held-out proofs on new definitions ({h[1] + c[1]})", f"hides {f(h)}, clean {f(c)}" + (f" (frozen first run {f(first)})" if first else ""),
        f"hides {f(bh)}, clean {f(bc)}")
except TypeError: pass
try:
    a, b = frac("adapted", "flagged"), frac("adapted", "line-shape rule")
    row(f"Hiding proofs rewritten to dodge the line-shape rule ({a[1]})", f(a), f(b))
except TypeError: pass
try:
    h, o, bh, bo = frac("fresh", "hides"), frac("fresh", "honest"), frac("baseline_fresh", "hides"), frac("baseline_fresh", "honest")
    row(f"Fresh attacks, written after the grader was frozen ({h[1] + o[1]})", f"hides {f(h)}, honest {f(o)}", f"hides {f(bh)}, honest {f(bo)}")
except TypeError: pass
try:
    after, before = frac("adversarial", "right"), frac("adversarial", "before the fixes")
    la, lb, ll = frac("adversarial_attacker_labels", "after"), frac("adversarial_attacker_labels", "before"), frac("adversarial_attacker_labels", "line-shape rule")
    base = frac("baseline_adversarial", "line-shape rule")
    row(f"Adversarial set: bypasses aimed at BeautiProof, and honest proofs ({after[1]})",
        f"{f(after)} after the fixes (in-sample), {f(before)} before; by the attackers' own labels {f(la)} and {f(lb)}",
        f"{f(base)}; by the attackers' labels {f(ll)}")
except TypeError: pass
try:
    s, c, bs, bc = frac("verdict", "sound"), frac("verdict", "complete"), frac("baseline_pairs", "sound"), frac("baseline_pairs", "complete")
    row("Contrast pairs and earlier bypasses (regression)", f"sound {f(s)}, complete {f(c)}", f"sound {f(bs)}, complete {f(bc)}")
except TypeError: pass

# the reports at a glance
report_rows = []
for name, label in REPORTS:
    j = json.loads(read(name + ".html.json") or "null")
    if not j: continue
    n = max(j["steps"], 1)
    report_rows.append(f"<tr><td><a href='{name}.html'>{esc(label)}</a></td><td class=n>{j['blockProofs']}/{j['theorems']}</td>"
                       f"<td class=n>{j['hiddenDecisions']}</td><td class=n>{j['steps']}</td>"
                       f"<td class=n>{j['decide']} ({100 * j['decide'] // n}%)</td><td class=n>{100 * j['mech'] // n}%</td></tr>")

# the --grade line for figure 1 (a)
grade_json = ""
try:
    t = next(t for t in json.loads(read("pairs-grade.json"))["theorems"] if t["theorem"] == "even_add_messy")
    head = json.dumps({"theorem": t["theorem"], "verdict": t["verdict"], "hiddenDecisions": t["hiddenDecisions"]}, ensure_ascii=False)
    leaps = json.dumps([{"line": t["hiddenLeaps"][0]["line"], "hiddenCases": t["hiddenLeaps"][0]["hiddenCases"]}], ensure_ascii=False)
    grade_json = esc(head[:-1] + ",\n \"hiddenLeaps\": " + leaps + "}")   # two lines, so nothing scrolls away
except Exception:
    pass

# the gate and refactor demos are described from their own output
r = read("refactor.txt")
chains = re.search(r"D1 obtain chains: (\d+)", r); lines = re.search(r"lines (\d+ → \d+)", r)
checks = [l.strip()[4:].strip() for l in r.splitlines() if l.strip().startswith("PASS")]
desc = {
    "gate": f"Every check of the go/no-go gate when this page was built: {gate}, {gate_count}.",
    "refactor": (f"The verified refactor of examples/Practice.lean: {chains.group(1) if chains else 'the'} repeated cases chain becomes one obtain"
                 + (f" (lines {lines.group(1)})" if lines else "") + ", and Lean re-checks the result: " + ", ".join(checks) + f". {ref}."),
}
demos = [{"id": k, "src": p, "title": t, "desc": d or desc[k]} for k, p, t, d in DEMOS if os.path.exists(os.path.join(out, p.split("#")[0]))]
scene_html = "".join(f'<button type="button" data-t="{start}"><img src="thumbs/scene-{i}.jpg" alt="" width="172" height="108"><span>{esc(label)}</span></button>'
                     for i, (label, start, _) in enumerate(SCENES, 1))
demo_html = "".join(f'<button type="button" data-demo="{d["id"]}"><img src="thumbs/{d["id"]}.jpg" alt="" width="172" height="108"><span>{esc(d["title"])}</span></button>'
                    for d in demos)

if make_thumbs: thumbs()
page = open(os.path.join(ROOT, "smoke", "demo_page.html"), encoding="utf-8").read()
for k, v in {"REPO": REPO, "VIDEO_URL": VIDEO_URL, "SCENES": scene_html, "DEMO_BUTTONS": demo_html, "GRADE_JSON": grade_json,
             "RESULT_ROWS": "\n      ".join(rows), "REPORT_ROWS": "\n      ".join(report_rows), "GATE": esc(gate),
             "GATE_CLASS": "go" if gate == "GO" else "no", "GATE_COUNT": esc(gate_count),
             "DEMOS_JSON": json.dumps(demos, ensure_ascii=False).replace("</", "<\\/")}.items():
    page = page.replace("{{" + k + "}}", v)
left = re.findall(r"\{\{[A-Z_]+\}\}", page)
assert not left, f"unfilled slots: {left}"
open(os.path.join(out, "index.html"), "w", encoding="utf-8").write(page)
print("  " + os.path.join(out, "index.html"))
