inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- controls for T4.c2: the same `try` pair under all_goals / <;> / iterate
theorem k_allgoals_try {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  all_goals (try (rw [Nat.add_right_comm]; exact Even.ss ‹_›)); try simpa using h2

theorem k_chain_try {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> (try (rw [Nat.add_right_comm]; exact Even.ss ‹_›)) <;> try simpa using h2

-- c6: `case _ | _` (wildcard tags) with `first`
theorem c6_case_wild {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  case _ | _ => first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- c7: `next` twice with the same text (each case visible) - expect pass? (each bullet shows its own search)
theorem c7_iterate {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  iterate 2 first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)
