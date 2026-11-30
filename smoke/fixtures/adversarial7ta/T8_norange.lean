-- ta7 probe T8: a lemma with no source range is taken for one Lean generated
import Lean
open Lean Elab Command Meta

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

-- n1: the same lemma, added by three lines of meta code (no declaration range)
run_cmd liftTermElabM do
  let ty ← inferType (mkConst ``sum_append)
  addDecl <| .thmDecl { name := `sum_append_m, levelParams := [], type := ty, value := mkConst ``sum_append }

attribute [simp] sum_append_m

theorem n1_meta_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega

-- n2: the same lemma made by a macro of this file
macro "mk_lemma" : command =>
  `(@[simp] theorem sum_append_mm (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys)
mk_lemma

theorem n2_macro_simp (xs : List Nat) : sum (xs.reverse ++ []) = sum xs := by
  induction xs <;> simp_all [sum] <;> omega
