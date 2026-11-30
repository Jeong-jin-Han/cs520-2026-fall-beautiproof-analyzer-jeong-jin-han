-- Writing into the file from the live editor (gate G5): /save puts a block-built proof in place
-- of `sorry`, /macros writes a saved tactic and uses it wherever its steps follow one another.
inductive Even : Nat → Prop
  | zero : Even 0
  | ss {n : Nat} : Even n → Even (n + 2)

theorem even_four : Even 4 := by
  apply Even.ss
  apply Even.ss
  apply Even.zero

theorem even_six : Even 6 := by
  apply Even.ss
  apply Even.ss
  apply Even.ss
  apply Even.zero

theorem even_two_four : Even 2 ∧ Even 4 := by
  constructor
  · apply Even.ss
    apply Even.zero
  · apply Even.ss
    apply Even.ss
    apply Even.zero

theorem even_eight : Even 8 := by
  sorry

-- a goal whose quick proof hides a choice: `constructor` picks Or.inl (saving it must be refused)
theorem even_or : Even 4 ∨ Even 5 := by
  sorry
