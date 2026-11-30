-- ta6 probe G: follow-ups
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- P6b: = D.p6_tag_clash, but the impossible cases close with `h.elim` (no lemma in their term)
theorem p6b_tag_clash (n : Nat) (h : (False ∨ False) ∨ (Even n ∨ Even (n + 1))) :
    Even (n + 2) ∨ Even (n + 3) := by
  rcases h with (h | h) | h | h <;> first | exact h.elim | exact .inl (.ss h) | exact .inr (.ss h)

-- control for P6b: no impossible cases: must be flagged
theorem c11_two (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> first | exact h.elim | exact .inl (.ss h) | exact .inr (.ss h)

-- P11d: a project lemma named like a generated proof, proved on its own (no other project lemma)
theorem helper.proof_1 (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

section
attribute [local simp] helper.proof_1
theorem p11d_proofname (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega
end
