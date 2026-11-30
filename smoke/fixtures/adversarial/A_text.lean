-- ta6 probe A: judgments that still read the source text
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

@[simp] theorem sum_append_s (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys

-- control (= Pairs.bad_simp_attr): must be flagged
theorem c1_simp_attr (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega

-- P1: the same proof; the hidden lemma's name sits in a block comment
theorem p1_block_comment (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum] /- sum_append_s -/; omega

-- control: `‹_›` where three `Even` hypotheses fit: must be flagged (unnamed)
theorem c2_anon {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero => simpa using h2
  | @ss k _ ih =>
    rw [Nat.add_right_comm]
    exact Even.ss ‹_›

-- P2: the same, `‹_›` on the next line
theorem p2_anon_newline {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero => simpa using h2
  | @ss k _ ih =>
    rw [Nat.add_right_comm]
    exact Even.ss
      ‹_›

-- P2b: `‹_›` spelled out as `(by assumption)`
theorem p2b_by_assumption {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero => simpa using h2
  | @ss k _ ih =>
    rw [Nat.add_right_comm]
    exact Even.ss (by assumption)

-- P14: an honest term proof; ".rec" appears only in a comment
theorem p14_term_comment (a b : Prop) (h : a ∧ b) : b ∧ a :=
  -- no .rec here
  ⟨h.2, h.1⟩
