-- ta7 probe T7: `--only` (grading just the exercises)
inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- the student's own helper, never named in --only: buries a decision
theorem helper {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- the exercise: one visible step
theorem even_add {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  exact helper h1 h2
