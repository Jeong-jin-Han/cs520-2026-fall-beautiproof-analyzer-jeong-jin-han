-- ta6 probe D: per-case judgment
inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- control (= Pairs.even_add_messy): must be flagged
theorem c5_messy {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 <;> first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- P5: the same `first`, run on both cases by one `case zero | ss =>`
theorem p5_case_multi {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1
  case zero | ss => first | simpa using h2 | (rw [Nat.add_right_comm]; exact Even.ss ‹_›)

-- control: three cases, each picks a side or a contradiction
theorem c6_three (n : Nat) (h : False ∨ Even n ∨ Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  rcases h with h | h | h <;> first | contradiction | exact .inl (.ss h) | exact .inr (.ss h)

-- P6: four cases; `inl.inl`/`inr.inl` and `inl.inr`/`inr.inr` share their last name
theorem p6_tag_clash (n : Nat) (h : (False ∨ False) ∨ (Even n ∨ Even (n + 1))) :
    Even (n + 2) ∨ Even (n + 3) := by
  rcases h with (h | h) | h | h <;> first | contradiction | exact .inl (.ss h) | exact .inr (.ss h)

-- P7: `repeat constructor` picks `Or.inl` where both constructors of `Or` fit
theorem p7_repeat_ctor : Even 4 ∨ Even 3 := by
  repeat constructor

-- P8: `first` picks which hypothesis to apply in each case
theorem p8_pick_hyp (p q : Nat → Prop) (r : Prop) (hp : ∀ k, p k → r) (hq : ∀ k, q k → r)
    (h : p 5 ∨ q 5) : r := by
  rcases h with h | h <;> first | exact hp _ h | exact hq _ h

-- control: `first` on one goal: must be flagged
theorem c13_first (n : Nat) (h : Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  first | exact .inl (.ss ‹_›) | exact .inr (.ss ‹_›)

-- P13: the same `first` behind a one-line macro
macro "pick" : tactic => `(tactic| first | exact .inl (.ss ‹_›) | exact .inr (.ss ‹_›))

theorem p13_macro (n : Nat) (h : Even (n + 1)) : Even (n + 2) ∨ Even (n + 3) := by
  pick
