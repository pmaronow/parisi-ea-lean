module
public import Parisi.AtomicApproximation.Statements.Grids

namespace Parisi.AtomicApproximation.Proofs

open MeasureTheory Set

private lemma iic_disjoint_singleton {α : Type} [Preorder α] {x y : α} (hxy : x < y) :
    Disjoint (Iic x) {y} := by
  rw [Set.disjoint_singleton_right]
  intro h
  exact lt_irrefl y (lt_of_le_of_lt (Set.mem_Iic.mp h) hxy)

private lemma iic_union_singleton_subset {α : Type} [Preorder α] {x y : α} (hxy : x < y) :
    Iic x ∪ {y} ⊆ Iic y := by
  rintro z (hz | hz)
  · exact Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hz) hxy.le)
  · rw [Set.mem_singleton_iff.mp hz]
    exact Set.mem_Iic.mpr le_rfl

public theorem CdfGap : Parisi.AtomicApproximation.CdfGapStatement := by
  intro ν x y hxy
  have hsum : ν.toMeasure.real (Iic x ∪ {y}) =
      ν.toMeasure.real (Iic x) + ν.toMeasure.real {y} :=
    MeasureTheory.measureReal_union (iic_disjoint_singleton hxy) (measurableSet_singleton y)
  rw [← hsum]
  exact MeasureTheory.measureReal_mono (iic_union_singleton_subset hxy)

end Parisi.AtomicApproximation.Proofs
