module
public import Parisi.AtFixedPoint.Statements.Root

@[expose] public section
namespace Parisi.AtFixedPoint

theorem fixedPoint_unique_of_adapters (hField : FieldAverageStatement)
    (hRoot : InteriorRootAdapterStatement) : Targets.fixedPoint_uniqueStatement := by
  intro p
  have h := hRoot hField p
  have hs : IsFixed p (fixedPoint p) := Classical.epsilon_spec h.exists
  exact ⟨hs, fun _ hq => h.unique hq hs⟩

theorem selectedRoot_of_field_unique (hField : FieldAverageStatement)
    (hUnique : Targets.fixedPoint_uniqueStatement) : SelectedRootStatement := by
  intro p
  refine ⟨(hUnique p).1, ?_⟩
  intro r hr he
  let q : UnitQ := ⟨r, Set.Ioo_subset_Icc_self hr⟩
  have hq : IsFixed p q := ⟨hr, he.trans (hField p q).2.2⟩
  exact congrArg Subtype.val ((hUnique p).2 q hq)

end Parisi.AtFixedPoint
