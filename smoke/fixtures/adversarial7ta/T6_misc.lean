-- ta7 probe T6: text left in the verdict, `opaque`, `where`
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- m1: an honest short proof; a block comment mentions native_decide
theorem m1_comment (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum] /- no native_decide here -/ <;> omega

-- m2: the hidden lemma is an `opaque` constant with a simp attribute
@[simp] opaque sum_append_o (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys

theorem m2_opaque_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega
