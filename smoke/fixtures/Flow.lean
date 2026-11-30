-- Expectations: `-- @decide` / `-- @frame` / `-- @mech` = role of the first step on the line,
-- `@why:<text>` = some explanation for that line contains <text>.

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with                                   -- @decide @why:`List.append` recurses on `xs` @why:`ys` would get stuck
  | nil => simp [sum]                                 -- @mech
  | cons x xs ih =>
    show x + sum (xs ++ ys) = (x + sum xs) + sum ys   -- @mech
    rw [ih, Nat.add_assoc]                            -- @mech

theorem revAcc_eq (xs acc : List Nat) : revAcc xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with                  -- @decide @why:generalize `acc`
  | nil => rfl                                        -- @mech
  | cons x xs ih =>
    show revAcc xs (x :: acc) = (x :: xs).reverse ++ acc  -- @mech
    rw [ih]                                           -- @mech
    simp                                              -- @mech

theorem sum_append_messy (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs <;> simp_all [sum] <;> omega           -- @decide

inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

theorem even_add {m n : Nat} (h1 : Even m) (h2 : Even n) : Even (m + n) := by
  induction h1 with                                   -- @decide @why:derivation
  | zero => simpa using h2                            -- @mech
  | @ss k _ ih =>
    have e : k + 2 + n = (k + n) + 2 := by omega      -- @frame
    rw [e]                                            -- @decide
    exact Even.ss ih                                  -- @frame

theorem not_even_one : ¬ Even 1 := by
  intro h                                             -- @frame
  cases h                                             -- @mech

theorem exists_even : ∃ n, Even (n + 2) := by
  refine ⟨0, ?_⟩                                      -- @decide
  exact Even.ss Even.zero                             -- @frame

theorem even_four : Even 4 := by
  apply Even.ss                                       -- @frame
  apply Even.ss                                       -- @frame
  exact Even.zero                                     -- @frame

theorem even_or : Even 2 ∨ Even 3 := by
  left                                                -- @decide
  exact Even.ss Even.zero                             -- @frame
