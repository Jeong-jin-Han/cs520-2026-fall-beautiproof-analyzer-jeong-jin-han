-- ta6 probe B: a lemma inside an instance
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- control (= Pairs.bad_decide_inst): must be flagged
instance : Decidable (∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys) :=
  isTrue sum_append

theorem c3_decide_inst : ∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys := by
  decide

-- P3: the same answer wrapped in `id`
instance : Decidable (∀ xs ys : List Nat, sum (ys ++ xs) = sum ys + sum xs) :=
  id (isTrue fun xs ys => sum_append ys xs)

theorem p3_decide_id : ∀ xs ys : List Nat, sum (ys ++ xs) = sum ys + sum xs := by
  decide

-- P3b: through the library's `decidable_of_iff`
instance : Decidable (∀ xs ys zs : List Nat, sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs) :=
  decidable_of_iff True ⟨fun _ xs ys zs => by rw [sum_append, sum_append], fun _ => trivial⟩

theorem p3b_decide_iff : ∀ xs ys zs : List Nat, sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs := by
  decide

-- P9: a Prop-valued class instance carries the proof; the step names only `Holds.out`
class Holds (p : Prop) : Prop where
  out : p

instance : Holds (∀ xs : List Nat, sum (xs ++ [0]) = sum xs) :=
  ⟨fun xs => by rw [sum_append]; simp [sum]⟩

theorem p9_holds : ∀ xs : List Nat, sum (xs ++ [0]) = sum xs := by
  exact Holds.out
