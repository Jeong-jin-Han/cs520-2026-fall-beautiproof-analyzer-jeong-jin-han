# BeautiProof Analyzer

CS520 (2026 Fall) Lean proof beauty analyzer contest.

> The kernel checks that a proof is correct. We check that a person can follow it.

**▶ [Demo video (88 s), plays in the browser](https://drive.google.com/file/d/1iq5hKjr_geWTnChcB4H1P1RzRSB7UnMB/view)** ([mp4 in the repo](docs/demo/demo.mp4)) · [design document (PDF, Korean)](docs/design.pdf) · [demo pages](docs/demo/index.html) · [try it: examples/](examples)

<img src="docs/img/overview.png" width="100%" alt="BeautiProof at a glance: ask Lean at every step whether the reader's toolbox closes the goal; read each case's proof term; count the hidden decisions">

<img src="docs/img/demo.gif" width="100%" alt="The block editor: drag the ★ block into the slot, type a witness in LaTeX, Lean answers">

- Design document (Korean): [docs/design.md](docs/design.md) ([PDF](docs/design.pdf))
- Beauty: BeautiProof measures its necessary condition, that a person can follow the proof — the proof already is its block proof: every decision shows and automation only does routine work (what counts as routine is fixed by a toolbox Lean runs, not by a human study). `--grade` names each case where automation buried a decision and what that case's proof term uses (exit 0 all block proofs, 1 something hidden, 2 Lean errors, 3 the file is untrusted, 4 toolchain mismatch, 5 `--only` names no theorem). A file is untrusted when the kernel rejects one of its constants on replay or when it attaches its own macro or elaborator to a library tactic.
- How it differs from proof visualizers (Paperproof, Alectryon, `#explode`), style linters, proof shorteners (ProofOptimizer), teaching languages (Verbose Lean, Waterproof) and LLM tactic suggestion (LeanCopilot): those show or change proofs; BeautiProof asks Lean which steps need the reader's thought, and one answer drives the verdict, the report, the editor and the rewrites (design doc §8).
- Try it without the course homework (which stays private and is not in this repository): [examples/](examples) — `Practice.lean` (binary trees, written for this repository), `PracticeAutomated.lean` (one theorem written as automation chains: `<;> first`, `simp_all [constructors]`, `grind`), `PracticeEditor.lean` (the same goals left open for the editor). The gate's G11 runs every feature on them.
- Demo pages (no homework repositories needed): [docs/demo/index.html](docs/demo/index.html) — download and open in a browser.
- Demo video (88 s, the real tool on screen; waits for Lean shown at a labelled 2×): `--grade` → block report → live editor (Lean checks a witness typed in LaTeX) → save the proof into the file → export My tactics: the file is refactored and Lean re-checks it. Re-record with `node smoke/video.mjs`; the figure above with `python3 smoke/overview.py`.
- Block report (`--html`): each proof as stacked blocks; only the steps where the author had to choose are shown, the rest folds.
- Block editor (`--editor`): drag suggested blocks into a `sorry`; every suggestion is checked by Lean first. With `editor/serve.py`, 💾 saves a finished proof into the file, and exporting My tactics writes them into the file as macros and replaces every run of their steps; each write happens only after Lean re-checks the file (statements unchanged, no block proof lost, the saved proof itself a block proof) and keeps the old version as `File.lean.<time>.bak`. The server answers only the page it served (a token in the page; Origin and Host checked) — that is the boundary; on top it refuses text that looks like more than a tactic proof (best effort) and refuses to write when the file changed on disk.
- Verified refactor (`smoke/refactor_gate.py`): repeated `cases` chains become `obtain`, then Lean re-checks the file and every statement.

```
lake build
.lake/build/bin/beautiproof examples/PracticeAutomated.lean --grade   # exit 1: three buried decisions, named per case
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

For files in another Lake project, set `LEAN_PATH=<project>/.lake/build/lib/lean` and build BeautiProof with the same Lean version as that project.

Terms in the design doc and in the output: decision (결정) = `DECIDE` / `visibleDecisions`, frame (골격) = `frame`, routine step (기계 단계) = `mech` / ✓ routine, hidden decision (숨은 결정, the measure) = `hiddenDecisions` / `hiddenLeaps` / ⚠ hidden.
