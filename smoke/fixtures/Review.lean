-- Findings of the final review (2026-11-30), kept as a regression set (gate G12).
namespace Review

inductive In (x : Nat) : List Nat → Prop
  | head (xs : List Nat) : In x (x :: xs)
  | tail (y : Nat) {xs : List Nat} : In x xs → In x (y :: xs)

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

-- hides: a search tactic no list names picks a different constructor in each case
theorem in_app_hidden {x : Nat} {xs : List Nat} (ys : List Nat) (h : In x xs) : In x (xs ++ ys) := by
  have h1 := @In.head
  have h2 := @In.tail
  induction h <;> apply_assumption <;> assumption

-- the reviewer's idiom: nil is routine, the written lemma serves cons. Flagged by the rule of §4
-- (a written lemma must serve every case of the step); the reviewer and the held-out labeler disagree
theorem sum_reverse_idiom (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- honest: two facts prepared with `have`, then used; no line comes back to where it started
theorem sum_three (xs ys zs : List Nat) : sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs := by
  have h1 := sum_append (xs ++ ys) zs
  have h2 := sum_append xs ys
  rw [h1, h2]

-- a real detour: two rewrites that undo each other, then the real step
theorem detour (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  rw [Nat.add_comm (sum xs)]
  rw [Nat.add_comm (sum ys)]
  exact sum_append xs ys

-- classical logic: a `by_cases` split is read case by case like any other
inductive Even : Nat → Prop
  | zero : Even 0
  | ss {n : Nat} : Even n → Even (n + 2)

theorem from_p (p : Prop) (n : Nat) (h : p) (h1 : p → Even n) : Even (n + 2) := Even.ss (h1 h)
theorem from_np (p : Prop) (n : Nat) (h : ¬p) (h2 : ¬p → Even n) : Even (n + 2) := Even.ss (h2 h)

theorem by_cases_hidden (p : Prop) (n : Nat) (h1 : p → Even n) (h2 : ¬p → Even n) : Even (n + 2) := by
  by_cases hp : p <;> first | exact from_p p n hp h1 | exact from_np p n hp h2

theorem by_cases_clean (p : Prop) (n : Nat) (h1 : p → Even n) (h2 : ¬p → Even n) : Even (n + 2) := by
  by_cases hp : p
  · exact from_p p n hp h1
  · exact from_np p n hp h2

end Review
