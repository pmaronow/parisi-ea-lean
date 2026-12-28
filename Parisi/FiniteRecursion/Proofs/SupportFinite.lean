module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Set

private lemma support_finite_of_ae_mem_finset (μ : Measure UnitQ) (s : Finset UnitQ)
    (hs : ∀ᵐ x ∂μ, x ∈ s) : μ.support.Finite := by
  have hclosed : IsClosed (s : Set UnitQ) := (Finset.finite_toSet s).isClosed
  have hae : ∀ᵐ x ∂μ, x ∈ (s : Set UnitQ) := by
    filter_upwards [hs] with x hx
    exact Finset.mem_coe.mpr hx
  exact (Finset.finite_toSet s).subset (Measure.support_subset_of_isClosed hclosed hae)

public theorem SupportFinite : Parisi.FiniteRecursion.SupportFiniteStatement := by
  unfold Parisi.FiniteRecursion.SupportFiniteStatement
  intro ν hν
  obtain ⟨s, hs⟩ := hν
  exact support_finite_of_ae_mem_finset ν.toMeasure s hs

end Parisi.FiniteRecursion.Proofs
