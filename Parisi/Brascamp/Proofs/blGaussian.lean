module
public import Parisi.Brascamp.Statements.Moments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

namespace Parisi.Brascamp.Proofs

open MeasureTheory Parisi.Local

private lemma sqNorm_nonneg_bl {I : Type} [Fintype I] (x : I → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

private lemma sqNorm_continuous_bl (I : Type) [Fintype I] :
    Continuous (fun x : I → ℝ => sqNorm x) := by
  unfold sqNorm
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

private lemma gauss_integrable_bl (I : Type) [Fintype I] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : I → ℝ => Real.exp (-b * sqNorm x)) volume := by
  have h : Integrable (fun x : I → ℝ => ∏ i, Real.exp (-b * x i ^ 2))
      (Measure.pi fun _ : I => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (fun _ : I => integrable_exp_neg_mul_sq hb)
  have hfun : (fun x : I → ℝ => Real.exp (-b * sqNorm x)) =
      fun x : I → ℝ => ∏ i, Real.exp (-b * x i ^ 2) := by
    funext x
    unfold sqNorm
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun]
  exact h

private lemma pointwise_bound_bl {a b u : ℝ} (hb : 0 < b) (hab : b = a / 2) :
    u * Real.exp (-a * u) ≤ Real.exp (-b * u) / b := by
  have h1 : b * u ≤ Real.exp (b * u) := by
    have := Real.add_one_le_exp (b * u)
    linarith
  have hE : Real.exp (-b * u) = Real.exp (-a * u) * Real.exp (b * u) := by
    rw [← Real.exp_add]
    congr 1
    rw [hab]
    ring
  have hpos : 0 < Real.exp (-a * u) := Real.exp_pos _
  rw [le_div_iff₀ hb, hE]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

public theorem blGaussian : Parisi.blGaussianStatement := by
  intro I inst a ha
  have hb : (0 : ℝ) < a / 2 := by linarith
  have hG : Integrable (fun x : I → ℝ => Real.exp (-(a / 2) * sqNorm x) / (a / 2)) volume :=
    (gauss_integrable_bl I hb).div_const (a / 2)
  refine Integrable.mono' hG ?_ ?_
  · have hs := sqNorm_continuous_bl I
    exact (hs.mul (Real.continuous_exp.comp (hs.const_mul (-a)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hnn : 0 ≤ sqNorm x * Real.exp (-a * sqNorm x) :=
      mul_nonneg (sqNorm_nonneg_bl x) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact pointwise_bound_bl (a := a) (b := a / 2) hb rfl

end Parisi.Brascamp.Proofs
