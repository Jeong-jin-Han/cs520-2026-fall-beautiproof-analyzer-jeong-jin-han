-- ta6 probe E: a project lemma under a name that looks generated
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- control (= Pairs.bad_local_simp): must be flagged
section
attribute [local simp] sum_append
theorem c7_local_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega
end

-- control: one step, lemma under a plain name (= Pairs.bad_simp_attr shape): must be flagged
theorem plain_name (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys
section
attribute [local simp] plain_name
theorem c8_single (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega
end

-- P11b: same as c8_single, lemma named like an equation lemma
theorem helper.eq_1 (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys
section
attribute [local simp] helper.eq_1
theorem p11b_eqname (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega
end

-- P11c: same as c8_single, lemma named like a generated proof
theorem helper.proof_1 (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys
section
attribute [local simp] helper.proof_1
theorem p11c_proofname (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega
end

-- P11: same as c7_local_simp, lemma name starts with `_`
@[simp] theorem _sum_app (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys

theorem p11_underscore (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega
