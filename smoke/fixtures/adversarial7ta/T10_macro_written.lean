-- ta7 probe T10: a lemma named only inside a macro of this file counts as written
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- control (= Pairs.sum_append2_messy): a user tactic: flagged
set_option hygiene false in
macro "sum_tac" : tactic => `(tactic| (induction xs <;> simp_all [sum] <;> omega))

theorem c_sum_tac (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  sum_tac

-- w1: the lemma lives only in the macro body; the step reads `constructor <;> my_simp`
macro "my_simp" : tactic => `(tactic| simp [sum_append])

theorem w1_macro_lemma (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys ∧ sum (ys ++ xs) = sum ys + sum xs := by
  constructor <;> my_simp

-- w2: one goal, the macro picks the lemma
theorem w2_macro_one (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  my_simp
