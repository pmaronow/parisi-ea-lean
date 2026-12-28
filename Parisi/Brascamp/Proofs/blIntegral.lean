module
public import Parisi.Brascamp.Statements.Transport

namespace Parisi.Brascamp.Proofs

open MeasureTheory

public theorem blIntegral : Parisi.blIntegralStatement := by
  unfold Parisi.blIntegralStatement
  intro I _ n e P μ q g c hc hT hq hg hbound
  have hE : MeasurableEmbedding (Parisi.blCoords e) :=
    (Parisi.blCoords e).toHomeomorph.toMeasurableEquiv.measurableEmbedding

  have hgT : Integrable (fun y => g (Parisi.blCoords e y)) μ :=
    hT.integrable_comp_of_integrable hg

  have hdiv : Integrable (fun y => g (Parisi.blCoords e y) / c) μ :=
    hgT.div_const c
  have hqInt : Integrable q μ := by
    refine Integrable.mono' hdiv hq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    show ‖q y‖ ≤ g (Parisi.blCoords e y) / c
    rw [Real.norm_of_nonneg (hbound y).1, le_div_iff₀ hc, mul_comm]
    exact (hbound y).2
  refine ⟨hqInt, ?_⟩
  have hcq : Integrable (fun y => c * q y) μ := hqInt.const_mul c
  have hmono : ∫ y, c * q y ∂μ ≤ ∫ y, g (Parisi.blCoords e y) ∂μ :=
    integral_mono hcq hgT (fun y => (hbound y).2)
  have hcst : c * ∫ y, q y ∂μ = ∫ y, c * q y ∂μ := (integral_const_mul c q).symm
  have hchg : ∫ y, g (Parisi.blCoords e y) ∂μ = ∫ x, g x ∂P.toMeasure :=
    hT.integral_comp hE g
  rw [hcst, ← hchg]
  exact hmono

end Parisi.Brascamp.Proofs
