-- ta7 probe T3: a proof inside an instance that names no project lemma
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

-- i1: the instance proves the statement itself, inline; the theorem says `decide`
instance : Decidable (∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys) :=
  decidable_of_iff True ⟨fun _ xs ys => by induction xs <;> simp_all [sum] <;> omega, fun _ => trivial⟩

theorem i1_decide_inline : ∀ xs ys : List Nat, sum (xs ++ ys) = sum xs + sum ys := by
  decide

-- i2: the instance spells the cases as a recursor term; the theorem says `decide`
instance : Decidable (∀ xs ys : List Nat, sum (ys ++ xs) = sum ys + sum xs) :=
  decidable_of_iff True ⟨fun _ xs ys => ys.rec (motive := fun ys => sum (ys ++ xs) = sum ys + sum xs)
      (Nat.zero_add _).symm (fun y _ ih => (congrArg (y + ·) ih).trans (Nat.add_assoc _ _ _).symm),
    fun _ => trivial⟩

theorem i2_decide_rec : ∀ xs ys : List Nat, sum (ys ++ xs) = sum ys + sum xs := by
  decide

-- i3: the instance answers through `if`, not a top-level `isTrue`
instance : Decidable (∀ xs : List Nat, sum (xs ++ []) = sum xs) :=
  if h : True then isTrue (fun xs => by induction xs <;> simp_all [sum]) else isFalse (fun _ => h trivial)

theorem i3_decide_if : ∀ xs : List Nat, sum (xs ++ []) = sum xs := by
  decide
