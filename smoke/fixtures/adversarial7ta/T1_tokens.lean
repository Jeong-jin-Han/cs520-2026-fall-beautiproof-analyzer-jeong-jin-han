-- ta7 probe T1: automation spelled with a token the name lists do not hold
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

-- control (= Pairs.bad_grind_or): flagged
theorem c_grind_or (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> grind [Even.ss]

-- t1: the same with `grind?`
theorem t1_grind_q (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> grind? [Even.ss]

@[simp] theorem sum_append_s (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys

-- control (= Pairs.bad_simp_attr): flagged
theorem c_simp_attr (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega

-- t2: the same with `simp_all?`
theorem t2_simp_all_q (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all? [sum]; omega

-- t3: the same with `simp_all!`
theorem t3_simp_all_bang (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all! [sum]; omega

-- control (= Pairs.sum_reverse_messy / AI ai_sum_reverse): flagged
theorem c_ai (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- t4: the same with `simp_all?`
theorem t4_chain_q (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all? [sum, sum_append] <;> omega
