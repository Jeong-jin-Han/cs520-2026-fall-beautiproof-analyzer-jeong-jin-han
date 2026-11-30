def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- control (Pairs.sum_reverse_messy): flagged
theorem rev_messy (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- the lemma moved into a hypothesis before the chain
theorem rev_have (xs : List Nat) : sum xs.reverse = sum xs := by
  have h := sum_append
  induction xs <;> simp_all [sum] <;> omega

-- even_add_messy with the rewrite lemma as a hypothesis
theorem even_have {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  have hc := Nat.add_right_comm
  have hs := @Even.ss
  induction h1 <;> simp_all
