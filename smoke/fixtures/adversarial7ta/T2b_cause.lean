def two : Nat := 2
def isZero : Nat → Bool
  | 0 => true
  | _ => false
def len : List Nat → Nat
  | [] => 0
  | _ :: xs => 1 + len xs

theorem k1_nonrec : two = 2 := rfl
theorem k2_match : isZero 0 = true := rfl
theorem k3_structural : len [] = 0 := rfl
example : len [] = 0 := rfl
