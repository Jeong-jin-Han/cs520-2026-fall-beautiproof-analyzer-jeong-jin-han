/-
  A practice file for trying BeautiProof without the course homework (which stays private).
  Binary trees and membership, written for this repository in the way a student writes proofs.

    .lake/build/bin/beautiproof examples/Practice.lean --grade
    .lake/build/bin/beautiproof examples/Practice.lean --html practice.html
    python3 smoke/refactor_gate.py examples/Practice.lean .

  PracticeAutomated.lean has one theorem written the way an automated prover writes it,
  PracticeEditor.lean has the same goals left open for the block editor.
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

theorem mirror_mirror (t : Tree) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [mirror]
    rw [ihl, ihr]

theorem size_mirror (t : Tree) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [mirror, size]
    rw [ihl, ihr]
    omega

theorem length_flatten (t : Tree) : t.flatten.length = t.size := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [flatten, size, List.length_append, List.length_cons]
    omega

theorem flatten_mirror (t : Tree) : t.mirror.flatten = t.flatten.reverse := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [mirror, flatten, List.reverse_append, List.reverse_cons]
    rw [ihl, ihr]
    simp

theorem mem_mirror {x : Nat} {t : Tree} (h : Mem x t) : Mem x t.mirror := by
  induction h with
  | here => exact Mem.here
  | left _ ih => exact Mem.right ih
  | right _ ih => exact Mem.left ih

theorem exists_mem (t : Tree) (h : t ≠ .leaf) : ∃ x, Mem x t := by
  cases t with
  | leaf => contradiction
  | node l v r =>
    exists v
    exact Mem.here

theorem node_of_mem {x : Nat} {t : Tree} (h : Mem x t) : ∃ l v r, t = .node l v r := by
  cases h with
  | here => exact ⟨_, _, _, rfl⟩
  | left _ => exact ⟨_, _, _, rfl⟩
  | right _ => exact ⟨_, _, _, rfl⟩

-- the nested `cases … | intro` below is what the verified refactor turns into one `obtain`
theorem size_pos_of_mem {x : Nat} {t : Tree} (h : Mem x t) : 0 < t.size := by
  have h2 := node_of_mem h
  cases h2 with
  | intro l h2 =>
    cases h2 with
    | intro v h2 =>
      cases h2 with
      | intro r h2 =>
        subst h2
        simp only [size]
        omega

theorem mem_flatten {x : Nat} {t : Tree} (h : Mem x t) : x ∈ t.flatten := by
  induction h with
  | here => simp [flatten]
  | left _ ih => simp [flatten, ih]
  | right _ ih => simp [flatten, ih]

-- a member exists: then the mirrored tree has it, and the tree is not a leaf
theorem mem_mirror_ne_leaf (t : Tree) (h : ∃ x, Mem x t) : ∃ x, Mem x t.mirror ∧ t ≠ .leaf := by
  cases h with
  | intro x hx =>
    exists x
    constructor
    · exact mem_mirror hx
    · intro heq
      subst heq
      cases hx

end Practice
