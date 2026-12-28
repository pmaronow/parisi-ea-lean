module
public import Parisi.Gaussian.Statements.Analysis
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem gaussianFinitePi : GaussianFinitePiStatement :=
  fun _ _ => Measure.infinitePi_eq_pi (fun _ => gaussianReal 0 1)

theorem gaussianRestriction_of_finitePi
    (hpi : GaussianFinitePiStatement) : GaussianRestrictionStatement := by
  intro I s
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val), ?_⟩
  rw [hpi s]
  exact Measure.infinitePi_map_restrict (fun _ : I => gaussianReal 0 1)

theorem gaussianProduct_of_finitePi
    (hpi : GaussianFinitePiStatement) : GaussianProductStatement := by
  intro 𝕜 _ I _ g hg
  rw [hpi I]
  unfold standard at *
  exact ⟨Integrable.fintype_prod (f := g) hg,
    integral_fintype_prod_eq_prod (E := fun _ : I => ℝ) g⟩

theorem gaussianAbsExp : GaussianAbsExpStatement :=
  fun C => integrable_exp_mul_abs (X := id)
    (integrable_exp_mul_gaussianReal C) (integrable_exp_mul_gaussianReal (-C))

theorem gaussianEnvelope_of_product
    (hp : GaussianProductStatement) (ha : GaussianAbsExpStatement) :
    GaussianEnvelopeStatement := by
  intro I _ C
  have h := (hp ℝ I (fun _ x => Real.exp (C * |x|)) (fun _ => ha C)).1
  unfold envelope
  simpa only [mul_add, mul_one, Finset.mul_sum, Real.exp_add, Real.exp_sum]
    using h.const_mul (Real.exp C)

theorem gaussianSteinData_of_bounds
    (ha : GaussianAbsExpStatement) (hb : GaussianGrowthBoundStatement)
    (ht : GaussianGrowthTransferStatement) : GaussianSteinDataStatement := by
  rintro f hf ⟨C, _, hC⟩
  exact ht f _ hf ((ha (C + 1)).const_mul (Real.exp C))
    (fun x => hb C x (f x) (deriv f x) (hC x))

theorem gaussianStein_of_data
    (hd : GaussianSteinDataStatement) (ha : GaussianSteinAdapterStatement) :
    GaussianSteinStatement := by
  intro f hf hC
  obtain ⟨hder, h₀, h₁, hx⟩ := hd f hf hC
  exact ⟨hx, h₁, ha f (deriv f) hder h₀ h₁ hx⟩

end Parisi
