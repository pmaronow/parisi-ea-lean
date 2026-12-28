module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

public theorem ceNormalized : Parisi.ceNormalizedStatement := by
  intro ν h hE hc hsq
  have hcont : Continuous (Parisi.ceU h) := by
    unfold Parisi.ceU
    exact (continuous_const.mul
      (Real.continuous_cosh.comp (continuous_const.add continuous_id))).div_const _
  have hsqInt : MeasureTheory.Integrable (fun y => Parisi.ceU h y ^ 2) ν.toMeasure := by
    refine MeasureTheory.Integrable.mono' hE (hcont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    show ‖Parisi.ceU h y ^ 2‖ ≤ Parisi.ceEnvelope y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq y
  have hmemLp : MeasureTheory.MemLp (Parisi.ceU h) 2 ν.toMeasure :=
    (MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hsqInt
  have hden : 0 < 2 * Real.cosh h := by
    have := Real.cosh_pos h
    linarith
  have hne : 2 * Real.cosh h ≠ 0 := hden.ne'
  have hdiv : Parisi.ceMean h ν = Parisi.Cascade.coshMean h ν / (2 * Real.cosh h) := by
    unfold Parisi.ceMean Parisi.ceU Parisi.Cascade.coshMean
    exact MeasureTheory.integral_div _ _
  have hpos : 0 < Parisi.ceMean h ν := by
    rw [hdiv]
    exact div_pos (by linarith) hden
  have hnorm : Parisi.Cascade.coshMean h ν = 2 * Real.cosh h * Parisi.ceMean h ν := by
    rw [hdiv]
    field_simp
  exact ⟨hmemLp, hpos, hnorm⟩

end Parisi.CavityEvaluation.Proofs
