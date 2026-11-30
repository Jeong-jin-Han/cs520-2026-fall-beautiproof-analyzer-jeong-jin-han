-- ta6 probe F: a chain that leaves its goal to the next line
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

section
attribute [local simp] sum_append
-- control (= Pairs.bad_local_simp): must be flagged
theorem c9_local_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega

-- P12: the same, `omega` moved to its own line
theorem p12_leave (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum]
  omega
end

-- control (= AIProofs.ai_sum_reverse, labelled HIDES): must be flagged
theorem c10_ai (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- P12b: the same AI proof, `omega` on its own line
theorem p12b_ai_leave (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append]
  omega
