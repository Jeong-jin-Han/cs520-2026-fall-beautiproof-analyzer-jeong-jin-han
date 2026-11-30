-- ta7 probe T9: the file gives `<;>` (a trailing token) a syntax of its own
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

macro:1 (name := mySeq) (priority := high) x:tactic " <;> " y:tactic:2 : tactic =>
  `(tactic| focus ($x:tactic; all_goals ($y:tactic)))

-- s1: the exact text of AIProofs.ai_sum_reverse (flagged without the line above)
theorem s1_same_text (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega
