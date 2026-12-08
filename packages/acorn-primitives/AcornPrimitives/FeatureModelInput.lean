module

public import AcornContracts.FeatureConstants
public import AcornPrimitives.FeatureConsumers

public section

namespace Acorn.Features

abbrev ModelAge := Fin (Acorn.FeatureConstants.optionMaxDuration + 1)

@[expose] def ModelAge.advance (age : ModelAge) : ModelAge :=
  ⟨min (age.val + 1) Acorn.FeatureConstants.optionMaxDuration, by
    have := Nat.min_le_right (age.val + 1) Acorn.FeatureConstants.optionMaxDuration
    omega⟩

theorem ModelAge.advance_val (age : ModelAge) :
    age.advance.val = min (age.val + 1) Acorn.FeatureConstants.optionMaxDuration := by
  rfl

theorem ModelAge.advance_bounds (age : ModelAge) :
    age.val ≤ age.advance.val ∧ age.advance.val ≤ age.val + 1 := by
  have := age.isLt
  simp only [ModelAge.advance]
  omega

def ModelAge.feature (dimension : Dimension) (age : ModelAge) : FeatIdx dimension :=
  FeatIdx.fromHash dimension (Rng.hash3 0x6f7074696d65 0 age.val.toUInt64)

def modelInputCosted {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    Costed (SwiftTd.ActiveSet dimension) :=
  match criterion with
  | .discounted => Costed.pure base
  | .differential => do
    let slot ← Costed.op .hashFeature (age.feature dimension)
    insertCosted base slot

def modelInput {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) : SwiftTd.ActiveSet dimension :=
  (modelInputCosted criterion base age).val

theorem modelInputCosted_val {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (modelInputCosted criterion base age).val = modelInput criterion base age := by
  rfl

theorem modelInputCosted_within (κ : Costs) {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    (modelInputCosted criterion base age).Within κ
      (κ .hashFeature + (κ .insert +
        (Library.contains.control (κ .visit + κ .compare) base.indices.length +
          Library.append.control (κ .visit) base.indices.length))) := by
  unfold modelInputCosted
  cases criterion
  · exact (Costed.pure_within _ κ).mono (Nat.zero_le _)
  · exact Costed.bind_within (Costed.op_within _ _ κ) (insertCosted_within κ base _)

theorem modelInput_def {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    modelInput criterion base age = match criterion with
      | .discounted => base
      | .differential => insert base (age.feature dimension) := by
  cases criterion <;>
    simp only [modelInput, modelInputCosted, Costed.pure_val, Costed.bind_val, Costed.op_val,
      insertCosted_val]

theorem modelInput_order {dimension : Dimension} (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) :
    (modelInput .differential base age).indices = base.indices ++
      (if age.feature dimension ∈ base.indices then [] else [age.feature dimension]) := by
  rw [modelInput_def]
  exact insert_order base (age.feature dimension)

theorem modelInput_preserves {dimension : Dimension} (criterion : Criterion)
    (base : SwiftTd.ActiveSet dimension) (age : ModelAge) (feature : FeatIdx dimension)
    (member : feature ∈ base.indices) : feature ∈ (modelInput criterion base age).indices := by
  cases criterion
  · rw [modelInput_def]
    exact member
  · rw [modelInput_def]
    exact (mem_insert _ _ _).mpr (Or.inl member)

theorem modelInput_membership {dimension : Dimension} (base : SwiftTd.ActiveSet dimension)
    (age : ModelAge) (feature : FeatIdx dimension) :
    feature ∈ (modelInput .differential base age).indices ↔
      feature ∈ base.indices ∨ feature = age.feature dimension := by
  rw [modelInput_def]
  exact mem_insert _ _ _

end Acorn.Features
