module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma log_le_affine_of_pos (a x : ℝ) (hx : 0 < x) :
    Real.log x ≤ x / Real.exp a - 1 + a := by
  have hpos : 0 < x / Real.exp a := div_pos hx (Real.exp_pos a)
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div hx.ne' (Real.exp_pos a).ne', Real.log_exp] at h1
  linarith

private lemma integral_affine_eq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (a : ℝ) (hf : Integrable f μ) :
    (∫ y, (f y / Real.exp a - 1 + a) ∂μ) = (∫ y, f y ∂μ) / Real.exp a - 1 + a := by
  have h1 : Integrable (fun y => f y / Real.exp a - 1) μ :=
    (hf.div_const _).sub (integrable_const 1)
  rw [integral_add h1 (integrable_const a), integral_sub (hf.div_const _) (integrable_const 1),
    integral_div]
  simp

public theorem caLogTangent : Parisi.caLogTangentStatement := by
  unfold Parisi.caLogTangentStatement
  intro X _ μ _ f a hpos hf hlog hmean
  have hc : 0 < Real.exp a := Real.exp_pos a
  have hint : Integrable (fun y => f y / Real.exp a - 1 + a) μ :=
    ((hf.div_const (Real.exp a)).sub (integrable_const 1)).add (integrable_const a)
  have hmono : (∫ y, Real.log (f y) ∂μ) ≤ ∫ y, (f y / Real.exp a - 1 + a) ∂μ :=
    integral_mono hlog hint (fun y => log_le_affine_of_pos a (f y) (hpos y))
  rw [integral_affine_eq μ f a hf] at hmono
  have hq : (∫ y, f y ∂μ) / Real.exp a ≤ Real.exp a / Real.exp a := by
    gcongr
  rw [div_self hc.ne'] at hq
  linarith

end Parisi.CavityApproximation.Proofs
