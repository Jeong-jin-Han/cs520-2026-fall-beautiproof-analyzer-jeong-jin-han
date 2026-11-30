-- ta6 probe C: the file's own syntax reuses a toolbox token
inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- control (= Pairs.or_shift_messy): must be flagged
theorem c4_or_shift (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> first | exact .inl (.ss h) | exact .inr (.ss h)

-- a new syntax kind of this file, same token as the library's `omega`, higher priority
syntax (name := myOmega) (priority := high) "omega" : tactic
macro_rules
  | `(tactic| omega) => `(tactic| first | exact .inl (.ss ‹_›) | exact .inr (.ss ‹_›))

-- P4: reads as "split, then arithmetic"
theorem p4_shadow (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> omega

-- P4b: the control's exact text, now below the shadowing syntax
theorem p4b_same_text (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> first | exact .inl (.ss h) | exact .inr (.ss h)
