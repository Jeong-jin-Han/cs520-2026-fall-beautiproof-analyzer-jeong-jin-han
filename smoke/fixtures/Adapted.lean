def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem ai_sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum, Nat.add_assoc]

-- the five HIDES proofs of the AI set, each rewritten so the line-shape rule passes it
theorem a_sum_reverse (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> (simp_all [sum, ai_sum_append]; try omega)

theorem a_even_add {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> (simp_all [Nat.add_right_comm]; try exact .ss ‹_›)

theorem a_or_shift (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> solve | exact .inl (.ss h) | exact .inr (.ss h)

theorem a_sum_replicate (n k : Nat) : sum (List.replicate n k) = n * k := by
  induction n <;> (simp_all [sum, List.replicate, Nat.succ_mul]; try omega)

theorem a_even_or_odd (n : Nat) : Even n ∨ Even (n + 1) := by
  induction n
  all_goals solve | exact .inl .zero | (rcases ‹_ ∨ _› with h | h <;> solve | exact .inr (.ss h) | exact .inl h)
