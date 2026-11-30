-- Base file for the rewrite oracle gate (G8). No sorry here.
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih]; omega

theorem even_four : Even 4 := by
  apply Even.ss
  apply Even.ss
  exact Even.zero

theorem lit : (1 : Nat) + 1 = 2 := by
  rfl

theorem sub_self' (a : Nat) : a - a = 0 := by
  omega

private def two : Nat := 2

theorem two_pos : 0 < two := by
  decide
