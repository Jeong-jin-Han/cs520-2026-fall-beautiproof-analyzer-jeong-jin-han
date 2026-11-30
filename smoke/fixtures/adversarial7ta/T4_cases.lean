-- ta7 probe T4: one tactic run on several cases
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

-- control (= AIProofs.ai_sum_reverse, adversarial c10_ai): flagged
theorem c_ai (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- c1: the same body, run on both cases by `case nil | cons`
theorem c1_case_named (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs
  case nil | cons => simp_all [sum, sum_append] <;> omega

-- control (= adversarial c5_messy): flagged
theorem c_messy {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- c2: `first` spelled with `try`, run on both cases by `case zero | ss`
theorem c2_case_try {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  case zero | ss => (try (rw [Nat.add_right_comm]; exact Even.ss ‹_›)); try simpa using h2

-- c5: the wildcard alternative of `induction … with`
theorem c5_wildcard {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | _ => first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)
