-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.GaussianPositivity

@[expose] public section

namespace SpinGlass.W.WIT004

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

theorem main : SpinGlass.BP.WIT.TanhSquareAverageBounds := by
  intro v hv
  set s : ℝ≥0 := v.toNNReal with hs_def
  have hs : s ≠ 0 := by
    intro h
    rw [hs_def, Real.toNNReal_eq_zero] at h
    linarith
  have hsR : (s : ℝ) = v := Real.coe_toNNReal v hv.le
  have hcont : Continuous (fun y : ℝ => Real.tanh y ^ 2) :=
    Paper.gaussian_continuous_tanh.pow 2
  have hbound : ∀ y : ℝ, 0 ≤ Real.tanh y ^ 2 ∧ Real.tanh y ^ 2 ≤ 1 := by
    intro y
    have h1 : |Real.tanh y| < 1 := Real.abs_tanh_lt_one y
    have h2 : Real.tanh y ^ 2 < 1 := by
      have : Real.tanh y ^ 2 = |Real.tanh y| ^ 2 := (sq_abs _).symm
      rw [this]
      nlinarith [abs_nonneg (Real.tanh y)]
    exact ⟨sq_nonneg _, h2.le⟩
  have hint : Integrable (fun y : ℝ => Real.tanh y ^ 2) (gaussianReal 0 s) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound y).1]
        exact (hbound y).2))

  have key : SpinGlass.BP.WIT.tanhSquareAverage v = ∫ y, Real.tanh y ^ 2 ∂gaussianReal 0 s := by
    have h := scalarGaussianAverage_eq_standardNormal s
      (f := fun x : ℝ => Real.tanh x ^ 2) (hcont.measurable) 0
    unfold scalarGaussianAverage at h
    simp only [zero_add] at h
    rw [hsR] at h
    unfold SpinGlass.BP.WIT.tanhSquareAverage scalarGaussianHeat
    simpa using h.symm

  have hpos1 : 0 < ∫ y, Real.tanh y ^ 2 ∂gaussianReal 0 s := by
    apply Paper.gaussian_integral_pos_of_continuous_nonneg 0 s hs
      (fun y : ℝ => Real.tanh y ^ 2) hcont hint (fun y => (hbound y).1) 1
    exact pow_pos (Paper.tanh_pos one_pos) 2

  have hcont2 : Continuous (fun y : ℝ => 1 - Real.tanh y ^ 2) :=
    continuous_const.sub hcont
  have hint2 : Integrable (fun y : ℝ => 1 - Real.tanh y ^ 2) (gaussianReal 0 s) :=
    (integrable_const (1 : ℝ)).sub hint
  have hpos2 : 0 < ∫ y, (1 - Real.tanh y ^ 2) ∂gaussianReal 0 s := by
    apply Paper.gaussian_integral_pos_of_continuous_nonneg 0 s hs
      (fun y : ℝ => 1 - Real.tanh y ^ 2) hcont2 hint2 (fun y => by linarith [(hbound y).2]) 0
    simp
  have hsum : ∫ y, (1 - Real.tanh y ^ 2) ∂gaussianReal 0 s
      = 1 - ∫ y, Real.tanh y ^ 2 ∂gaussianReal 0 s := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint]
    simp
  rw [key]
  refine ⟨hpos1, ?_⟩
  linarith

end

end SpinGlass.W.WIT004
