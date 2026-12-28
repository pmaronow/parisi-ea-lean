module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory

private theorem standard_map_sqrt (v : ℝ) (hv : 0 ≤ v) :
    (Parisi.standard).map (fun z => Real.sqrt v * z) = gaussianReal 0 v.toNNReal := by
  unfold Parisi.standard
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]

private theorem integral_gaussian_eq (v : ℝ) (hv : 0 ≤ v) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ z, G z ∂gaussianReal 0 v.toNNReal = ∫ z, G (Real.sqrt v * z) ∂Parisi.standard := by
  have hm : Measurable (fun z : ℝ => Real.sqrt v * z) := measurable_const_mul _
  rw [← standard_map_sqrt v hv, integral_map hm.aemeasurable hG.aestronglyMeasurable]

private theorem smooth_eq_coleHopf (m v : ℝ) (hv : 0 ≤ v) {f : ℝ → ℝ} (hf : Measurable f)
    (h : ℝ) :
    Parisi.smooth m v f h = ColeHopfFoundation.ProbabilityTheory.coleHopf m v.toNNReal f h := by
  have hA : Measurable (fun z : ℝ => f (h + z)) := hf.comp (measurable_const_add h)
  have hE : Measurable (fun z : ℝ => Real.exp (m * f (h + z))) :=
    Real.measurable_exp.comp (hA.const_mul m)
  unfold Parisi.smooth ColeHopfFoundation.ProbabilityTheory.coleHopf
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    rw [integral_gaussian_eq v hv hA]
  · simp only [hm, ↓reduceIte]
    rw [integral_gaussian_eq v hv hE]
    ring

private theorem shifted_general (c m v : ℝ) (hv : 0 ≤ v) (h : ℝ) {A : ℝ → ℝ}
    (hA : Measurable A) (hL : ColeHopfFoundation.ProbabilityTheory.HasLinearGrowth A) :
    Parisi.smooth m v (fun y => c + A y) h =
      c + ColeHopfFoundation.ProbabilityTheory.coleHopf m v.toNNReal A h := by
  have hfun : (fun y => c + A y) = fun y => A y + c := funext fun y => add_comm c (A y)
  have hm : Measurable (fun y => A y + c) := hA.add_const c
  rw [hfun, smooth_eq_coleHopf m v hv hm h,
    ColeHopfFoundation.ProbabilityTheory.coleHopf_add_const hL hA c m v.toNNReal h]
  exact add_comm _ _

public theorem ShiftedStep : Parisi.FiniteRecursion.ShiftedStepStatement := by
  intro p ν s hs m v hv h
  have hc : Continuous (fun y : ℝ => ((s, y) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  have hA : Measurable (fun y : ℝ => Paper.parisiPotential (Real.sqrt p.t) ν (s, y)) :=
    ((Paper.continuous_parisiPotential (Real.sqrt p.t) ν).comp hc).measurable
  have hL : ColeHopfFoundation.ProbabilityTheory.HasLinearGrowth
      (fun y : ℝ => Paper.parisiPotential (Real.sqrt p.t) ν (s, y)) :=
    FRSB.parisiPotential_hasLinearGrowth (Real.sqrt p.t) ν s hs
  exact shifted_general (Real.log 2) m v hv h hA hL

end Parisi.FiniteRecursion.Proofs
