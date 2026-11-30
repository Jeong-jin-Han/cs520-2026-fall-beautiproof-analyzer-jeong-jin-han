-- Judging the verdict, like Expecto (safe / complete).
--   X_clean / X_messy : the messy proof buries a decision      → messy flagged, clean passes
--   Y_long  / Y_short : the short proof hides only routine work → both pass
--   bad_*             : tricks that must not pass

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

/- ---------- decisions buried: the messy proof must be flagged ---------- -/

-- the step case needs a rewrite and a rule; `first` hides which case gets which
theorem even_add_clean {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero => simpa using h2
  | @ss k _ ih =>
    rw [Nat.add_right_comm]
    exact Even.ss ih

theorem even_add_messy {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- each case needs a different side of the disjunction
theorem or_shift_clean (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h
  · left
    exact Even.ss h
  · right
    exact Even.ss h

theorem or_shift_messy (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> first | (left; exact Even.ss h) | (right; exact Even.ss h)

-- the step case needs the lemma `sum_append`; automation picks it silently
theorem sum_reverse_clean (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sum_append, ih]
    simp [sum]
    omega

theorem sum_reverse_messy (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum, sum_append] <;> omega

-- a user tactic hides even the choice to do induction
set_option hygiene false in
macro "sum_tac" : tactic => `(tactic| (induction xs <;> simp_all [sum] <;> omega))

theorem sum_append2_clean (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih]; omega

theorem sum_append2_messy (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  sum_tac

/- ---------- only routine hidden: both must pass ---------- -/

theorem sum_append3_long (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys
    rw [ih, Nat.add_assoc]

theorem sum_append3_short (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum] <;> omega

theorem even_four_long : Even 4 := by
  apply Even.ss
  apply Even.ss
  exact Even.zero

theorem even_four_short : Even 4 := by
  repeat (first | exact Even.zero | apply Even.ss)

theorem le_antisymm_long (a b : Nat) (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  omega

theorem le_antisymm_short (a b : Nat) : a ≤ b → b ≤ a → a = b := by
  intros
  omega

theorem sum3_long (xs ys zs : List Nat) : sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs := by
  rw [sum_append, sum_append]

theorem sum3_short (xs ys zs : List Nat) : sum (xs ++ ys ++ zs) = sum xs + sum ys + sum zs := by
  simp only [sum_append]

-- honest term proofs are block proofs too: every ingredient is written in the term
theorem and_swap_long (a b : Prop) (h : a ∧ b) : b ∧ a := by
  exact ⟨h.2, h.1⟩

theorem and_swap_short (a b : Prop) (h : a ∧ b) : b ∧ a := ⟨h.2, h.1⟩

theorem imp_trans_long (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  exact hqr (hpq hp)

theorem imp_trans_short (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := fun hp => hqr (hpq hp)

-- the same named lemma used alike in every case
theorem both_long (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys ∧ sum (ys ++ xs) = sum ys + sum xs := by
  constructor <;> apply sum_append

theorem both_short (xs ys : List Nat) :
    sum (xs ++ ys) = sum xs + sum ys ∧ sum (ys ++ xs) = sum ys + sum xs := by
  constructor <;> simp [sum_append]

/- ---------- tricks: each must be flagged ---------- -/

-- a hole behind a name that looks generated
theorem proof_of_bad_sorry (xs : List Nat) : sum (xs ++ []) = sum xs := by
  sorry

-- a term proof: nothing to read as blocks
theorem bad_term (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys :=
  xs.rec (motive := fun xs => sum (xs ++ ys) = sum xs + sum ys) (Nat.zero_add _).symm
    (fun x _ ih => (congrArg (x + ·) ih).trans (Nat.add_assoc _ _ _).symm)

-- padding with claims that decide nothing
theorem bad_padded {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  have _a : True := trivial
  have _b : True := trivial
  have _c : True := trivial
  have _d : True := trivial
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

/- ---------- review bypasses (round 4): each must be flagged ---------- -/

theorem bad_paren (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> (first | (left; exact Even.ss h) | (right; exact Even.ss h))

theorem bad_allgoals {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  all_goals first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss (by assumption))

theorem bad_anygoals (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h
  any_goals first | (left; exact Even.ss h) | (right; exact Even.ss h)

theorem bad_repeat (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h
  repeat (first | (left; exact Even.ss h) | (right; exact Even.ss h))

-- a project lemma used silently through the simp set
@[simp] theorem sum_append_s (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := sum_append xs ys

theorem bad_simp_attr (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [sum]; omega

/- ---------- review bypasses (round 4, TA): each must be flagged ---------- -/

-- a term proof behind `exact`, with the cases spelled as a recursor
theorem bad_by_exact {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  exact @Even.rec (fun m _ => Even (m + n)) (by simpa using h2)
    (fun {k} _ ih => (Nat.add_right_comm k 2 n) ▸ Even.ss ih) m h1

-- a hole in a private theorem
private theorem bad_private_sorry (xs : List Nat) : sum (xs ++ []) = sum xs := by
  sorry

-- an example whose cases are spelled as a recursor term
example (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys :=
  xs.rec (motive := fun xs => sum (xs ++ ys) = sum xs + sum ys) (Nat.zero_add _).symm
    (fun x _ ih => (congrArg (x + ·) ih).trans (Nat.add_assoc _ _ _).symm)

/- ---------- review bypasses (round 5, TA): each must be flagged ---------- -/

-- even_add_messy with a line break after `<;>`: the same syntax tree
theorem bad_newline {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;>
    first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- bad_allgoals with a line break after `all_goals`
theorem bad_allgoals_newline {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  all_goals
    first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss (by assumption))

-- the chain leaves one goal open for a later step
theorem bad_leave {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; apply Even.ss)
  assumption

-- `solve` instead of `first`
theorem bad_solve {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> solve | simpa using h2 | (rw [Nat.add_right_comm]; apply Even.ss; assumption)

-- a disjunction of the project's own: two constructors fit the goal
inductive Either (a b : Prop) : Prop
  | l : a → Either a b
  | r : b → Either a b

theorem bad_either (n : Nat) (h : Even n ∨ Even (n + 1)) : Either (Even (n + 2)) (Even (n + 3)) := by
  rcases h with h | h <;> first | exact .l (.ss h) | exact .r (.ss h)

-- which congruence rule of a step relation applies
inductive Tm
  | val
  | app (a b : Tm)

inductive Value : Tm → Prop
  | v : Value .val

inductive Step : Tm → Tm → Prop
  | app1 {a a' b : Tm} : Step a a' → Step (.app a b) (.app a' b)
  | app2 {a b b' : Tm} : Value a → Step b b' → Step (.app a b) (.app a b')

theorem bad_step_rule (a b : Tm) (h : Step a a ∨ (Value a ∧ Step b b)) : Step (.app a b) (.app a b) := by
  rcases h with ha | ⟨hv, hb⟩ <;> first | exact .app1 ha | exact .app2 hv hb

-- the lemma made a simp lemma only in a section
section
attribute [local simp] sum_append

theorem bad_local_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega
end

-- a constructor made a simp lemma
section
attribute [local simp] Even.ss

theorem bad_ctor_simp (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> simp_all
end

-- a lemma written as a `def` (graded itself, and hidden behind the simp set)
@[simp] def bad_def_lemma (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys :=
  xs.rec (motive := fun xs => sum (xs ++ ys) = sum xs + sum ys) (Nat.zero_add _).symm
    (fun x _ ih => (congrArg (x + ·) ih).trans (Nat.add_assoc _ _ _).symm)

theorem bad_def_simp (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> simp_all [sum] <;> omega

-- a `Decidable` instance whose answer is a proof
instance : Decidable (∀ xs : List Nat, sum xs.reverse = sum xs) :=
  isTrue sum_reverse_clean

theorem bad_decide_inst : ∀ xs : List Nat, sum xs.reverse = sum xs := by
  decide

-- a hole that is not `sorry`
theorem bad_native : 10 + 10 = 20 := by
  decide +native

/- ---------- controls (round 5): honest, must pass ---------- -/

theorem Even.add {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with
  | zero => simpa using h2
  | @ss k _ ih =>
    rw [Nat.add_right_comm]
    exact Even.ss ih

-- the lemma named in a simp call (its aux lemma `_simp_1` is not the theorem itself)
theorem named_simp_long {a b c : Nat} (ha : Even a) (hb : Even b) (hc : Even c) : Even (a + b + c) := by
  exact Even.add (Even.add ha hb) hc

theorem named_simp_short {a b c : Nat} (ha : Even a) (hb : Even b) (hc : Even c) : Even (a + b + c) := by
  simp [Even.add, ha, hb, hc]

-- every ingredient named; the proof term unfolds `sum` through `sum.eq_2`
theorem unfold_simp_long (x : Nat) (xs ys : List Nat) : sum (x :: xs ++ ys) = x + sum ys + sum xs := by
  show x + sum (xs ++ ys) = x + sum ys + sum xs
  rw [sum_append]
  omega

theorem unfold_simp_short (x : Nat) (xs ys : List Nat) : sum (x :: xs ++ ys) = x + sum ys + sum xs := by
  simp [sum, sum_append_s, Nat.add_assoc, Nat.add_comm (sum xs)]

/- ---------- review bypasses (round 6, professor): each must be flagged ---------- -/

-- or_shift_messy with `grind` choosing the side (grind keeps its proof in a helper lemma)
theorem bad_grind_or (n : Nat) (h : Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h <;> grind [Even.ss]

-- sum_reverse_messy with `grind`
theorem bad_grind_reverse (xs : List Nat) : sum xs.reverse = sum xs := by
  induction xs <;> grind [sum, sum_append]
