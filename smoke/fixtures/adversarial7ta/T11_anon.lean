inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- a1: two hypotheses of the very same proposition: no choice exists
theorem a1_dup {n : Nat} (h : Even n) (h' : Even n) : Even (n + 2) := by
  exact Even.ss ‹_›

-- a2: the type is written, `‹Even n›`, and still two fit
theorem a2_typed_dup {n : Nat} (h : Even n) (h' : Even n) : Even (n + 2) := by
  exact Even.ss ‹Even n›

-- a3: the witness of ∃ is chosen by `‹_›` with one hypothesis: hidden witness?
theorem a3_witness (h : Even 4) : ∃ k, Even k := by
  exact ⟨_, ‹_›⟩
