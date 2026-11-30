inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- g1 with the two arrow fields swapped: the choice case now comes first
inductive BothB : Prop
  | mk : (Even 4 ∨ Even 3) → True → BothB

theorem g1b_swapped : BothB := by
  constructor <;> first | trivial | exact .inl (.ss (.ss .zero))
