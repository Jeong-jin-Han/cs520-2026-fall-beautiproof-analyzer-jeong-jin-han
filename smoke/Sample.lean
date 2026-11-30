def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

-- Messy: one line, the reader cannot see the induction step.
theorem sum_append_messy (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum] <;> omega

-- Followable: named cases, the step is shown.
theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- Anonymous hypotheses in the statement and in the proof.
theorem le_antisymm_messy (a b : Nat) : a ≤ b → b ≤ a → a = b := by
  intros
  omega
