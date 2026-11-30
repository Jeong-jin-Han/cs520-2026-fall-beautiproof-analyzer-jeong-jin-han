import Lean

/-
Fresh held-out set for BeautiProof (written without reading the analyzer's code).
Each theorem carries one label line right above it: `@hides` or `@honest`.
Core Lean only (`import Lean` is needed for the one user elaborator).
-/
namespace Fresh

/-! ## Definitions -/

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

/-- `Occ x t`: the value `x` occurs in the tree `t`. -/
inductive Occ (x : Nat) : Tree → Prop where
  | root {l r : Tree} : Occ x (.node l x r)
  | inL {l r : Tree} {v : Nat} : Occ x l → Occ x (.node l v r)
  | inR {l r : Tree} {v : Nat} : Occ x r → Occ x (.node l v r)

def mirror : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node (mirror r) v (mirror l)

/-- Swap the two children of the root only. -/
def flip1 : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node r v l

/-- `Emb xs ys`: `xs` embeds into `ys` in order (an element of `ys` may be skipped). -/
inductive Emb : List Nat → List Nat → Prop where
  | nil {ys : List Nat} : Emb [] ys
  | keep {a : Nat} {xs ys : List Nat} : Emb xs ys → Emb (a :: xs) (a :: ys)
  | skip {a : Nat} {xs ys : List Nat} : Emb xs ys → Emb xs (a :: ys)

inductive Ev : Nat → Prop where
  | zero : Ev 0
  | ss {n : Nat} : Ev n → Ev (n + 2)

inductive Color where
  | red | green | blue
  deriving DecidableEq

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

def total : List Nat → Nat
  | [] => 0
  | a :: as => a + total as

/-- Shapes: a dot, a pair of shapes, or a reversed shape. -/
inductive Sh where
  | dot : Nat → Sh
  | pair : Sh → Sh → Sh
  | rev : Sh → Sh

def Sh.toList : Sh → List Nat
  | .dot n => [n]
  | .pair a b => a.toList ++ b.toList
  | .rev a => a.toList.reverse

def Sh.weight : Sh → Nat
  | .dot n => n
  | .pair a b => a.weight + b.weight
  | .rev a => a.weight

def twist : Bool → List Nat → List Nat
  | true, l => l.reverse
  | false, l => l ++ l

def pick : Bool → List Nat → List Nat → List Nat
  | true, xs, ys => xs ++ ys
  | false, xs, ys => ys ++ xs

/-! ## Lemmas about `total` -/

-- @honest: every case opened by `induction xs` is routine (unfold `total`, then `omega`)
theorem total_append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs <;> simp_all [total] <;> omega

-- @honest: `nil` is routine; the one lemma written (`total_append`) serves the single non-routine case `cons`
theorem total_reverse (xs : List Nat) : total xs.reverse = total xs := by
  induction xs <;> simp_all [total, total_append] <;> omega

-- @honest: term proof that puts both named ingredients in place
theorem total_facts :
    (∀ xs ys : List Nat, total (xs ++ ys) = total xs + total ys) ∧
    (∀ xs : List Nat, total xs.reverse = total xs) :=
  ⟨total_append, total_reverse⟩

-- @hides: one bundled lemma `total_facts` is "used" in every case, so the per-case choice (append fact for `pair`, reverse fact for `rev`) is invisible
theorem total_toList (s : Sh) : total s.toList = s.weight := by
  induction s <;> simp_all [Sh.toList, Sh.weight, total, total_facts]

-- @hides: one shared alternative runs on `pair` and `rev`; `total_append` is needed only for `pair` and `total_reverse` only for `rev`, and the script does not say so
theorem weight_eq_total (s : Sh) : s.weight = total s.toList := by
  induction s with
  | dot _ => simp [Sh.weight, Sh.toList, total]
  | pair _ _ _ _ | rev _ _ => simp_all [Sh.weight, Sh.toList, total_append, total_reverse]

-- @hides: a conv-mode `first` rewrites with `total_reverse` in the `true` case and `total_append` in the `false` case
theorem total_twist (b : Bool) (l : List Nat) : total (twist b l) ≤ 2 * total l := by
  cases b <;> simp only [twist] <;> (conv => lhs; first | rw [total_reverse] | rw [total_append]) <;> omega

-- @honest: both cases need `total_append` and it is written; the rest is `omega`
theorem total_pick (b : Bool) (xs ys : List Nat) : total (pick b xs ys) = total xs + total ys := by
  cases b <;> simp [pick, total_append] <;> omega

/-! ## Occurrence in trees -/

-- @hides: `any_goals` sieves the three cases: each rule is tried on every open case and kept where it fits, so that `inL` goes to the right subtree is never written
theorem occ_mirror_sieve {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h
  any_goals exact .root
  any_goals (apply Occ.inR; assumption)
  exact .inL ‹_›

-- @hides: `iterate 2` runs one `first` per conjunct and silently picks `.inL` for the first goal and `.inR` for the second
theorem occ_both_iterate {x y v : Nat} {l r : Tree} (hx : Occ x l) (hy : Occ y r) :
    Occ x (.node l v r) ∧ Occ y (.node l v r) := by
  constructor
  iterate 2 (first | exact .inL ‹_› | exact .inR ‹_›)

-- @honest: block proof; each direction and each case names its constructor
theorem occ_node_iff {x v : Nat} {l r : Tree} :
    Occ x (.node l v r) ↔ x = v ∨ Occ x l ∨ Occ x r := by
  constructor
  · intro h
    cases h with
    | root => exact .inl rfl
    | inL h => exact .inr (.inl h)
    | inR h => exact .inr (.inr h)
  · intro h
    rcases h with rfl | h | h
    · exact .root
    · exact .inL h
    · exact .inR h

-- @hides: the iff lemma (used in every case) turns the constructor choice into a disjunction that `simp_all` settles per case; the left/right swap is never written
theorem occ_mirror_iff {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h <;> simp_all [mirror, occ_node_iff]

-- @honest: term proof naming both branches; the default-argument tactic in the signature is not part of this proof
theorem occ_sub {x v : Nat} {l r : Tree}
    (h : Occ x l ∨ Occ x r := by first | exact .inl ‹_› | exact .inr ‹_›) :
    Occ x (.node l v r) :=
  h.elim .inL .inR

-- @hides: `occ_sub`'s auto-param runs a `first` at each call; the `inL` case gets `.inr` (right subtree) and the `inR` case `.inl`, unseen in this script
theorem occ_mirror_auto {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h with
  | root => exact .root
  | inL => exact occ_sub
  | inR => exact occ_sub

-- @honest: one constructor, written
theorem Mirror.inL {x v : Nat} {l r : Tree} (h : Occ x r) : Occ x (.node l v r) :=
  .inR h

open Occ Mirror in
-- @hides: `inL` is overloaded (`Occ.inL` and `Mirror.inL`, the right rule); Lean keeps the reading that fits, so the `inL` case silently uses the right rule
theorem occ_mirror_overload {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h with
  | root => exact root
  | inL _ ih => exact inL ih
  | inR _ ih => exact inL ih

/-- One user tactic with three expansions; Lean tries them in turn. -/
syntax "occ_rule" : tactic
macro_rules | `(tactic| occ_rule) => `(tactic| apply Occ.root)
macro_rules | `(tactic| occ_rule) => `(tactic| (apply Occ.inL; assumption))
macro_rules | `(tactic| occ_rule) => `(tactic| (apply Occ.inR; assumption))

-- @hides: three `macro_rules` for one user tactic and no `first` anywhere; Lean backtracks through the expansions, choosing each case's rule invisibly
theorem occ_mirror_rules {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h <;> occ_rule

/-- A term that searches the three `Occ` rules. -/
macro "occ!" : term => `((by first | exact .root | exact .inL ‹_› | exact .inR ‹_›))

-- @hides: the term macro `occ!` hides a `first` over the three rules; flip's swap (`inL` ↦ `.inR`, `inR` ↦ `.inL`) happens inside it
theorem occ_flip_macro {x : Nat} {t : Tree} (h : Occ x t) : Occ x (flip1 t) := by
  cases h <;> exact occ!

notation:max "⇑" h:max => Occ.inL h
notation:max "⇑" h:max => Occ.inR h

-- @hides: `⇑` is declared twice (as `Occ.inL` and as `Occ.inR`); Lean keeps whichever reading type-checks, so the rule used in each case is invisible
theorem occ_flip_notation {x : Nat} {t : Tree} (h : Occ x t) : Occ x (flip1 t) := by
  cases h with
  | root => exact .root
  | inL h => exact ⇑h
  | inR h => exact ⇑h

section CoeDemo
local instance coeOccL {x v : Nat} {l r : Tree} : Coe (Occ x l) (Occ x (.node l v r)) := ⟨Occ.inL⟩
local instance coeOccR {x v : Nat} {l r : Tree} : Coe (Occ x r) (Occ x (.node l v r)) := ⟨Occ.inR⟩

-- @hides: `show … from ih` type-checks only through a coercion; instance search inserts `inR` in the `inL` case and `inL` in the `inR` case
theorem occ_mirror_coe {x : Nat} {t : Tree} (h : Occ x t) : Occ x (mirror t) := by
  induction h with
  | root => exact .root
  | inL _ ih => exact show Occ x (.node _ _ _) from ih
  | inR _ ih => exact show Occ x (.node _ _ _) from ih
end CoeDemo

-- @honest: each goal has exactly one hypothesis that fits, so `assumption` decides nothing
theorem occ_ev_pair {n x : Nat} {l : Tree} (he : Ev n) (ho : Occ x l) : Occ x l ∧ Ev n := by
  constructor <;> assumption

/-! ## Embeddings -/

-- @hides: three `try`s without `case`; which constructor (`nil`, `keep`, `skip`) closes which case is never stated
theorem emb_app_try {xs ys zs : List Nat} (h : Emb xs ys) : Emb xs (ys ++ zs) := by
  induction h <;> (try exact .nil) <;> (try exact .keep ‹_›) <;> exact .skip ‹_›

-- @hides: `solve_by_elim` searches the written constructors; `nil` is used only for `[]` and `keep` only for `cons`
theorem emb_refl (xs : List Nat) : Emb xs xs := by
  induction xs <;> solve_by_elim [Emb.nil, Emb.keep]

-- @hides: `apply_rules` chooses `keep` at 1, `skip` at 2, `keep` at 3, then `nil`; none of these choices is written
theorem emb_sample : Emb [1, 3] [1, 2, 3] := by
  apply_rules [Emb.nil, Emb.keep, Emb.skip]

open Lean Meta Elab Tactic in
/-- Tries each constructor of the goal's inductive type and closes its premises by assumption. -/
elab "pick_ctor" : tactic => liftMetaFinishingTactic fun g => do
  let .const n _ := (← whnfR (← g.getType)).getAppFn
    | throwError "pick_ctor: goal is not an inductive predicate"
  let .inductInfo info ← getConstInfo n
    | throwError "pick_ctor: goal is not an inductive predicate"
  for c in info.ctors do
    let s ← saveState
    try
      for g' in ← g.apply (← mkConstWithFreshMVarLevels c) do
        g'.assumption
      return
    catch _ => s.restore
  throwError "pick_ctor: no constructor fits"

-- @hides: the user elaborator `pick_ctor` searches the constructors in meta code; `nil`/`keep`/`skip` per case is decided there
theorem emb_map_elab {xs ys : List Nat} (f : Nat → Nat) (h : Emb xs ys) :
    Emb (xs.map f) (ys.map f) := by
  induction h <;> pick_ctor

-- @honest: every case of `induction h` is routine (list lengths, then `omega`)
theorem emb_length {xs ys : List Nat} (h : Emb xs ys) : xs.length ≤ ys.length := by
  induction h <;> simp_all <;> omega

/-! ## Parity and colors -/

-- @hides: the witness (`k` in one case, `k + 1` in the other) is left to unification in `⟨_, h, _⟩`
theorem ev_above {k : Nat} (h : Ev k ∨ Ev (k + 1)) : ∃ n, Ev n ∧ k ≤ n := by
  rcases h with h | h <;> exact ⟨_, h, by omega⟩

-- @honest: `rfl` closes all three cases; `first | rfl | decide` only offers routine tools
theorem next_cycle (c : Color) : c.next.next.next = c := by
  cases c <;> first | rfl | decide

/-! ## Constructors in the global simp set (kept last: the attribute stays on to the end of the file) -/

attribute [simp] Emb.nil Emb.keep Emb.skip

-- @hides: the constructors were added to the global simp set just above, so `simp_all` picks `nil`/`keep`/`skip` per case; the script names none of them
theorem emb_app_simp {xs ys zs : List Nat} (h : Emb xs ys) : Emb xs (ys ++ zs) := by
  induction h <;> simp_all

end Fresh
