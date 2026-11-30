def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- control (= AIProofs.ai_sum_reverse): flagged
theorem c_ai (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- t4b: the same with `simp_all?` (no simp attribute anywhere)
theorem t4b_chain_q (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all? [sum, sum_append] <;> omega
