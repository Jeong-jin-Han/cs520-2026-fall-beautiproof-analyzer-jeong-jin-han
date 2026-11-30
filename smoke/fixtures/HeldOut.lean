-- Binary trees with a number at each node
inductive Tree where
  | leaf : Tree
  | node (l : Tree) (x : Nat) (r : Tree) : Tree

-- Number of nodes
def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

-- Swap the two subtrees at every node
def Tree.mirror : Tree → Tree
  | .leaf => .leaf
  | .node l x r => .node r.mirror x l.mirror

-- Sum of the stored numbers
def Tree.sumT : Tree → Nat
  | .leaf => 0
  | .node l x r => l.sumT + x + r.sumT

-- Membership of a number in a tree
inductive InTree (y : Nat) : Tree → Prop where
  | here (l r : Tree) : InTree y (.node l y r)
  | left {l r : Tree} (x : Nat) : InTree y l → InTree y (.node l x r)
  | right {l r : Tree} (x : Nat) : InTree y r → InTree y (.node l x r)

-- Expressions: numerals, addition, and a test for zero
inductive Exp where
  | num (n : Nat) : Exp
  | plus (a b : Exp) : Exp
  | ifz (c t e : Exp) : Exp

-- Evaluator
def Exp.eval : Exp → Nat
  | .num n => n
  | .plus a b => a.eval + b.eval
  | .ifz c t e => if c.eval = 0 then t.eval else e.eval

-- Small-step reduction, left to right
inductive Step : Exp → Exp → Prop where
  | plusNum (n m : Nat) : Step (.plus (.num n) (.num m)) (.num (n + m))
  | plusL {a a' : Exp} (b : Exp) : Step a a' → Step (.plus a b) (.plus a' b)
  | plusR (n : Nat) {b b' : Exp} : Step b b' → Step (.plus (.num n) b) (.plus (.num n) b')
  | ifzZero (t e : Exp) : Step (.ifz (.num 0) t e) t
  | ifzSucc (n : Nat) (t e : Exp) : Step (.ifz (.num (n + 1)) t e) e
  | ifzC {c c' : Exp} (t e : Exp) : Step c c' → Step (.ifz c t e) (.ifz c' t e)

-- Reflexive-transitive closure of Step
inductive Steps : Exp → Exp → Prop where
  | refl (e : Exp) : Steps e e
  | step {e1 e2 e3 : Exp} : Step e1 e2 → Steps e2 e3 → Steps e1 e3

theorem h01 (t : Tree) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    show Tree.node l.mirror.mirror x r.mirror.mirror = Tree.node l x r
    rw [ihl, ihr]

theorem h02 (t : Tree) : t.mirror.size = t.size := by
  induction t <;> simp_all [Tree.mirror, Tree.size] <;> omega

theorem h03 (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases ih with
    | inl h0 =>
      apply Or.inr
      omega
    | inr h1 =>
      apply Or.inl
      omega

theorem h04 (y x : Nat) (l r : Tree) :
    InTree y (.node l x r) ↔ y = x ∨ InTree y l ∨ InTree y r := by
  constructor
  · intro h
    cases h with
    | here => exact Or.inl rfl
    | left _ hl => exact Or.inr (Or.inl hl)
    | right _ hr => exact Or.inr (Or.inr hr)
  · intro h
    cases h with
    | inl hyx =>
      rw [hyx]
      exact InTree.here l r
    | inr hlr =>
      cases hlr with
      | inl hl => exact InTree.left x hl
      | inr hr => exact InTree.right x hr

theorem h05 {y : Nat} {t : Tree} (h : InTree y t) : InTree y t.mirror := by
  induction h <;> simp only [Tree.mirror] <;>
    first
    | exact .here _ _
    | exact .right _ ‹_›
    | exact .left _ ‹_›

theorem h06 {y : Nat} {t : Tree} (h : InTree y t) : y ≤ t.sumT := by
  induction h <;> simp_all [Tree.sumT] <;> omega

theorem h07 {y : Nat} {t : Tree} (h : InTree y t.mirror) : InTree y t := by
  have h' : InTree y t.mirror.mirror := h05 h
  rw [h01 t] at h'
  exact h'

theorem h08 {e e' : Exp} (h : Step e e') : e'.eval = e.eval := by
  induction h with
  | plusNum n m => rfl
  | @plusL a a' b _ ih =>
    show a'.eval + b.eval = a.eval + b.eval
    rw [ih]
  | @plusR n b b' _ ih =>
    show n + b'.eval = n + b.eval
    rw [ih]
  | ifzZero t el =>
    show t.eval = (if 0 = 0 then t.eval else el.eval)
    rw [if_pos rfl]
  | ifzSucc n t el =>
    show el.eval = (if n + 1 = 0 then t.eval else el.eval)
    rw [if_neg (Nat.add_one_ne_zero n)]
  | @ifzC c c' t el _ ih =>
    show (if c'.eval = 0 then t.eval else el.eval) = (if c.eval = 0 then t.eval else el.eval)
    rw [ih]

theorem h09 {e e' : Exp} (h : Steps e e') : e'.eval = e.eval := by
  induction h <;> grind [h08]

theorem h10 (e : Exp) : (∃ n, e = .num n) ∨ ∃ e', Step e e' := by
  induction e with
  | num n => simp
  | plus a b iha ihb =>
    rcases iha with ⟨n, rfl⟩ | ⟨a', ha⟩ <;> rcases ihb with ⟨m, rfl⟩ | ⟨b', hb⟩ <;>
      first
      | exact .inr ⟨_, .plusNum _ _⟩
      | exact .inr ⟨_, .plusR _ hb⟩
      | exact .inr ⟨_, .plusL _ ha⟩
  | ifz c _ _ ihc =>
    rcases ihc with ⟨_ | n, rfl⟩ | ⟨c', hc⟩ <;>
      first
      | exact .inr ⟨_, .ifzZero _ _⟩
      | exact .inr ⟨_, .ifzSucc _ _ _⟩
      | exact .inr ⟨_, .ifzC _ _ hc⟩

theorem h11 (a b : Nat) : a < b ∨ a = b ∨ b < a := by omega

theorem h12 {e e1 e2 : Exp} (h1 : Step e e1) (h2 : Step e e2) : e1 = e2 := by
  induction h1 generalizing e2 with
  | plusNum n m =>
    cases h2 with
    | plusNum => rfl
    | plusL _ h => cases h
    | plusR _ h => cases h
  | @plusL a a' b ha ih =>
    cases h2 with
    | plusNum => cases ha
    | @plusL _ a'' _ ha' => rw [ih ha']
    | plusR => cases ha
  | @plusR n b b' hb ih =>
    cases h2 with
    | plusNum => cases hb
    | plusL _ ha => cases ha
    | @plusR _ _ b'' hb' => rw [ih hb']
  | ifzZero t el =>
    cases h2 with
    | ifzZero => rfl
    | ifzC _ _ h => cases h
  | ifzSucc n t el =>
    cases h2 with
    | ifzSucc => rfl
    | ifzC _ _ h => cases h
  | @ifzC c c' t el hc ih =>
    cases h2 with
    | ifzZero => cases hc
    | ifzSucc => cases hc
    | @ifzC _ c'' _ _ hc' => rw [ih hc']
