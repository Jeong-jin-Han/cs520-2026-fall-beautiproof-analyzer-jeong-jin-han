-- ta7 probe T5: two cases with the same name
inductive Even : Nat → Prop
  | zero : Even 0
  | ss : Even n → Even (n + 2)

-- control: named fields, `first` picks the side in the second case: flagged
structure BothN : Prop where
  left : True
  right : Even 4 ∨ Even 3

theorem g_named : BothN := by
  constructor <;> first | trivial | exact .inl (.ss (.ss .zero))

-- g1: the same, but the fields are written as arrows (both binders are `a✝`)
inductive BothA : Prop
  | mk : True → (Even 4 ∨ Even 3) → BothA

theorem g1_arrow : BothA := by
  constructor <;> first | trivial | exact .inl (.ss (.ss .zero))

-- g2: a lemma with arrow premises, applied
theorem split2 {p q : Prop} : p → q → p ∧ q := fun a b => ⟨a, b⟩

theorem g2_apply_arrow : True ∧ (Even 4 ∨ Even 3) := by
  apply split2 <;> first | trivial | exact .inl (.ss (.ss .zero))

-- g3: `constructor` alone silently takes `Or.inl` (two constructors fit)
theorem g3_ctor_or : Even 4 ∨ Even 3 := by
  constructor
  exact .ss (.ss .zero)

-- g3 control: the same choice spelled out
theorem g3_left : Even 4 ∨ Even 3 := by
  left
  exact .ss (.ss .zero)
