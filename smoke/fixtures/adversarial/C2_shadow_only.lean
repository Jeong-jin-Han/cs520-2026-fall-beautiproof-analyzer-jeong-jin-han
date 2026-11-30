-- ta6 probe C2: C_shadow without the control, to see the exit code
inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

syntax (name := myOmega) (priority := high) "omega" : tactic
macro_rules
  | `(tactic| omega) => `(tactic| first | exact .inl (.ss ‹_›) | exact .inr (.ss ‹_›))

theorem p4_shadow (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> omega
