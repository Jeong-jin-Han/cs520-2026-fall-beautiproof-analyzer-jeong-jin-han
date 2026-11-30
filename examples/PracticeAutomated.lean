/-
  One theorem of Practice.lean written four ways. The first is a block proof; the other three
  are what an automated prover tends to write: one line where automation picks, case by case,
  which constructor to use. --grade names those buried choices and what each case's proof term uses.

    .lake/build/bin/beautiproof examples/PracticeAutomated.lean --grade
-/
namespace Practice

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

namespace Tree

def size : Tree → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

def mirror : Tree → Tree
  | leaf => leaf
  | node l v r => node r.mirror v l.mirror

def flatten : Tree → List Nat
  | leaf => []
  | node l v r => l.flatten ++ v :: r.flatten

end Tree

open Tree

/-- `Mem x t`: the value `x` sits somewhere in `t`. -/
inductive Mem (x : Nat) : Tree → Prop
  | here {l r : Tree} : Mem x (.node l x r)
  | left {l r : Tree} {v : Nat} : Mem x l → Mem x (.node l v r)
  | right {l r : Tree} {v : Nat} : Mem x r → Mem x (.node l v r)

theorem mem_mirror {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  induction h with
  | here => exact Mem.here
  | left _ ih => exact Mem.right ih
  | right _ ih => exact Mem.left ih

theorem mem_mirror_first {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  induction h <;> first | exact Mem.here | exact Mem.right ‹_› | exact Mem.left ‹_›

theorem mem_mirror_simp {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  induction h <;> simp_all [mirror, Mem.here, Mem.left, Mem.right]

theorem mem_mirror_grind {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  induction h <;> grind [mirror, Mem.here, Mem.left, Mem.right]

end Practice
