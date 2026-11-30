# BeautiProof Analyzer

An entry in the CS520 (Fall 2026) Lean proof beauty analyzer contest. BeautiProof finds and names the decisions that automation hides in a Lean proof.

> The kernel checks that a proof is correct. We check that a person can follow it.

**▶ [Watch the demo video (88 s) in your browser](https://drive.google.com/file/d/1luJcIH0VxaCMWXP3rbVMeXyeQSW85_2D/view)** ([mp4 in the repo](docs/demo/demo.mp4)) · [design document (PDF, Korean)](docs/design.pdf) · [demo pages](https://jeong-jin-han.github.io/cs520-2026-fall-beautiproof-analyzer-jeong-jin-han/demo/) · [examples](examples)

<img src="docs/img/overview.png" width="100%" alt="BeautiProof at a glance: ask Lean at every step whether the reader's toolbox closes the goal; read each case's proof term; count the hidden decisions">

<img src="docs/img/demo.gif" width="100%" alt="The block editor: drag the ★ block into the slot, type a witness in LaTeX, Lean answers">

## Try it

```
lake build
.lake/build/bin/beautiproof examples/PracticeAutomated.lean --grade   # exit 1: each automated version hides three decisions, named per case
.lake/build/bin/beautiproof File.lean --grade
.lake/build/bin/beautiproof File.lean --grade --only ex1,ex2 --given lemma1   # exercises + the student's own helpers
.lake/build/bin/beautiproof File.lean --grade --lemma-rule open   # a lemma written for the only non-routine case passes (design doc §7)
.lake/build/bin/beautiproof File.lean --html report.html
.lake/build/bin/beautiproof File.lean --editor editor.html
.lake/build/bin/beautiproof File.lean --json
python3 editor/serve.py File.lean [project]   # live editor at http://localhost:8765
python3 smoke/gate.py          # go/no-go checks (the homework checks G3/G3b run only where the private homework is)
bash smoke/demo.sh             # everything → tmp/demo/index.html
```

The course homework stays private and is not in this repository; [examples/](examples) stands in for it: `Practice.lean` (binary trees, written for this repository), `PracticeAutomated.lean` (`mem_mirror` once as a block proof and three times as automation chains: `<;> first`, `simp_all [constructors]`, `grind`) and `PracticeEditor.lean` (the same goals left open for the editor). The gate's G11 runs every feature on them. For files in another Lake project, set `LEAN_PATH=<project>/.lake/build/lib/lean` and build BeautiProof with the same Lean version as that project.

## What it does

- Beauty: BeautiProof measures a necessary condition for beauty, that a person can follow the proof. That means the proof is already its block proof: every decision is visible, and automation does only routine work (what counts as routine is fixed by a toolbox that Lean runs, not by a human study).
- Grader (`--grade`): names each case where automation buried a decision, and what that case's proof term uses (exit codes: 0 = all block proofs, 1 = something hidden, 2 = Lean errors, 3 = untrusted file, 4 = toolchain mismatch, 5 = `--only` matches no theorem). A file is untrusted when the kernel rejects one of its constants on replay, or when the file attaches its own macro or elaborator to a library tactic.
- Block report (`--html`): each proof drawn as stacked blocks; only the steps where the author had to choose are shown, and the rest is folded away.
- Block editor (`--editor`): drag suggested blocks into a `sorry`; Lean has already tried every suggestion. With `editor/serve.py`, 💾 saves a finished proof into the file, and exporting My tactics writes them into the file as macros, replacing every run of their steps; each write happens only after Lean re-checks the file (statements unchanged, no block proof lost, the saved proof itself a block proof) and keeps the old version as `File.lean.<time>.bak`. The server answers only the page it served (a token in the page; Origin and Host checked); that is the security boundary. On top of that, it rejects text that looks like more than a tactic proof (best effort) and refuses to write if the file has changed on disk.
- Verified refactor (`smoke/refactor_gate.py`): repeated `cases` chains become `obtain`, then Lean re-checks the file and every statement.
- How it differs from proof visualizers (Paperproof, Alectryon, `#explode`), style linters, proof shorteners (ProofOptimizer), teaching languages (Verbose Lean, Waterproof) and LLM tactic suggesters (LeanCopilot): those show or change proofs; BeautiProof asks Lean which steps the reader has to think about, and that one answer drives the verdict, the report, the editor and the rewrites (design doc §8).
- Demo video (88 s of the real tool; waits for Lean are sped up to 2× and labelled): the block report → `--grade` → live editor (Lean checks a witness typed in LaTeX) → save the proof into the file → export My tactics: the file is refactored and Lean re-checks it. To re-record the video, run `node smoke/video.mjs`; to redraw the figure above, run `python3 smoke/overview.py`.
- Demo pages (no homework repositories needed): [open them in your browser](https://jeong-jin-han.github.io/cs520-2026-fall-beautiproof-analyzer-jeong-jin-han/demo/); the same files are in [docs/demo/](docs/demo/).
- Design document (Korean): [docs/design.md](docs/design.md) ([PDF](docs/design.pdf)).

Terms in the design doc and in the output: decision (결정) = `DECIDE` / `visibleDecisions`, frame (골격) = `frame`, routine step (기계 단계) = `mech` / ✓ routine, hidden decision (숨은 결정, the measure) = `hiddenDecisions` / `hiddenLeaps` / ⚠ hidden.
