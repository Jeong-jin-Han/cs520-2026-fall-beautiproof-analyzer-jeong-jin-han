-- Open goals for the block editor. Each `sorry` becomes a slot.

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  sorry

theorem revAcc_eq (xs acc : List Nat) : revAcc xs acc = xs.reverse ++ acc := by
  sorry

theorem not_even_one : ¬ Even 1 := by
  sorry

theorem even_four : Even 4 := by
  sorry

theorem even_and (h : Even 2) : Even 2 ∧ Even 4 := by
  sorry

theorem exists_even : ∃ n, Even (n + 2) := by
  sorry

theorem add_two (k n : Nat) (h : Even (k + n)) : Even (k + 2 + n) := by
  sorry
