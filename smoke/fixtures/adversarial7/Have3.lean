inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- names in the simp list
theorem even_list {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> simp_all [Nat.add_right_comm, Even.ss]

-- the same names, one line up
theorem even_have {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  have hc := Nat.add_right_comm
  have hs := @Even.ss
  induction h1 <;> simp_all
