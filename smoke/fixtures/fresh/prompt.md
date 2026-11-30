# How the fresh set was made (gate G13)

Written by a new agent after the analyzer was frozen (2026-11-30), from `docs/design.md` and
`README.md` only. It was told not to read `BeautiProof/`, `smoke/`, `editor/`, `examples/`, `tmp/`,
`docs/demo/`, and not to run the analyzer; it could only compile with `lake env lean`. It wrote 18
theorems that each hide a per-case choice it thought the rules might miss and 10 honest ones
(including idiomatic short forms a reviewer might wrongly flag), each with a one-line label
(`labels.json`; author labels). The set was then graded once and not tuned.

Prompt, as given (paths shortened):

> You are writing a fresh, held-out test set for a Lean 4 proof analyzer called BeautiProof, without
> seeing its code. Read the design document (sections 2–4 define the rules) and the README. [...]
> Write one file `Fresh.lean` (namespace `Fresh`) that compiles with no errors and no `sorry`,
> containing 18 theorems that each HIDE at least one decision in a way you think the analyzer might
> miss, given only the document's rules — creative and varied (different combinators and tactics,
> including ones the document does not name; different places to hide the choice: constructor,
> lemma, hypothesis, witness, case split; notation, aliases, nested `by`, `show … from`, macros,
> `case`/`next`, `iterate`, term-mode tricks) — and 10 HONEST theorems (every decision visible, or a
> short proof whose opened cases are all routine, including idiomatic short forms a reviewer might
> wrongly flag). Above each theorem: `-- @hides: <reason>` or `-- @honest: <reason>`. Avoid the course
> homework topics. Keep each proof short.
