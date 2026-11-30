def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem ai_sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum, Nat.add_assoc]

theorem ai_sum_reverse (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, ai_sum_append, ih]
    simp only [sum]
    omega

theorem ai_revAcc_eq (xs acc : List Nat) : revAcc xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc <;> simp_all [revAcc]

theorem ai_even_add {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero =>
    rw [Nat.zero_add]
    exact h2
  | ss _ ih =>
    rw [Nat.add_right_comm]
    exact .ss ih

theorem ai_even_four : Even 4 := by
  repeat constructor

theorem ai_not_even_one : ¬ Even 1 := by
  intro h; cases h

theorem ai_or_shift (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h
  · exact .inl (.ss h)
  · exact .inr (.ss h)

theorem ai_even_double (n : Nat) : Even (2 * n) := by
  induction n <;> first | exact .zero | exact .ss ‹_›

theorem ai_sum_replicate (n k : Nat) : sum (List.replicate n k) = n * k := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [List.replicate_succ, sum, ih, Nat.succ_mul]
    omega

theorem ai_le_antisymm (a b : Nat) : a ≤ b → b ≤ a → a = b := by
  omega

theorem ai_even_or_odd (n : Nat) : Even n ∨ Even (n + 1) := by
  induction n with
  | zero => exact .inl .zero
  | succ n ih =>
    rcases ih with h | h
    · exact .inr (.ss h)
    · exact .inl h

theorem ai_sum3 (xs ys zs : List Nat) : sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs := by
  simp [ai_sum_append, Nat.add_assoc]
