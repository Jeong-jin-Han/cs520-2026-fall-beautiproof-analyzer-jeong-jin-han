-- ta7 probe T2: honest term proofs that mention a recursive function of the same file
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- f1: `rfl` as a term
theorem f1_nil_term : sum [] = 0 := rfl

-- f1 control: the same proof as a tactic
theorem f1_nil_tac : sum [] = 0 := by rfl

-- f2: a lemma applied by name, as a term
theorem f2_apply_term (xs : List Nat) : sum (xs ++ []) = sum xs + sum [] := sum_append xs []

-- f3: `exact` with `sum` written in the term
theorem f3_congr (xs ys : List Nat) (h : xs = ys) : sum xs = sum ys := by
  exact congrArg sum h

-- f4: an explicit `match`, every case on the page
theorem f4_match (n : Nat) (h : n = 0 ∨ n = 1) : n < 2 := by
  exact match h with
  | .inl h0 => by omega
  | .inr h1 => by omega

-- f4 control: the same match as a term proof
theorem f4_match_term (n : Nat) (h : n = 0 ∨ n = 1) : n < 2 :=
  match h with
  | .inl h0 => by omega
  | .inr h1 => by omega

-- f5: anonymous constructor, as `⟨h.2, h.1⟩` in the design doc, about `sum`
theorem f5_swap (xs : List Nat) (h : sum xs = 0 ∧ sum [] = 0) : sum [] = 0 ∧ sum xs = 0 := ⟨h.2, h.1⟩
