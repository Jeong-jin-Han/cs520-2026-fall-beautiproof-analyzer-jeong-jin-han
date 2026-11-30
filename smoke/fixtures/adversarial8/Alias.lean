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

-- control: fixed in round 7
theorem rev_have (xs : List Nat) : sum xs.reverse = sum xs := by
  have h := sum_append
  induction xs <;> simp_all [sum] <;> omega

-- v1: the lemma packed in a conjunction (not a ∀)
theorem rev_and (xs : List Nat) : sum xs.reverse = sum xs := by
  have h := And.intro sum_append trivial
  induction xs <;> simp_all [sum] <;> omega

-- v2: obtain instead of have
theorem rev_obtain (xs : List Nat) : sum xs.reverse = sum xs := by
  obtain ⟨h, -⟩ := And.intro sum_append trivial
  induction xs <;> simp_all [sum] <;> omega

-- v3: have ... := by exact
theorem rev_by (xs : List Nat) : sum xs.reverse = sum xs := by
  have h : ∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys := by exact sum_append
  induction xs <;> simp_all [sum] <;> omega

-- v4: let
theorem rev_let (xs : List Nat) : sum xs.reverse = sum xs := by
  let h := sum_append
  induction xs <;> simp_all [sum] <;> omega

-- v5: a lambda binder
theorem rev_fun (xs : List Nat) : sum xs.reverse = sum xs := by
  refine (fun (h : ∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys) => ?_) sum_append
  induction xs <;> simp_all [sum] <;> omega

-- v6: even_add with both lemmas packed
theorem even_and {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  have hcs := And.intro (@Nat.add_right_comm) (@Even.ss)
  induction h1 <;> simp_all
