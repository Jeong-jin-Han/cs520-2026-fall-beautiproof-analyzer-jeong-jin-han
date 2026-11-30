/-
  The goals of Practice.lean left open for the block editor. The proved originals stay in the
  file, so the check that no ★ path just cites the original of an exercise means something.

    .lake/build/bin/beautiproof examples/PracticeEditor.lean --editor editor.html
    python3 editor/serve.py examples/PracticeEditor.lean      # live: Lean answers each block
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

theorem mirror_mirror' (t : Tree) : t.mirror.mirror = t := by
  sorry

theorem mem_mirror' {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  sorry

theorem exists_mem' (t : Tree) (h : t ≠ .leaf) : ∃ x, Mem x t := by
  sorry

theorem node_of_mem' {x : Nat} {t : Tree} (h : Mem x t) : ∃ l v r, t = .node l v r := by
  sorry

end Practice
