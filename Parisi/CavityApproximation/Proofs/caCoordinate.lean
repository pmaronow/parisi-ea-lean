module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory
open Parisi

private lemma sq_le_pair (x w : ℝ) (hl : Real.exp (-|x|) ≤ w) (hu : w ≤ Real.exp |x|) :
    w ^ 2 ≤ Real.exp (2 * x) + Real.exp (-2 * x) := by
  have hw : 0 < w := lt_of_lt_of_le (Real.exp_pos _) hl
  have h1 : w * w ≤ Real.exp |x| * Real.exp |x| :=
    mul_le_mul hu hu hw.le (Real.exp_pos _).le
  have h2 : Real.exp |x| * Real.exp |x| = Real.exp (|x| + |x|) :=
    (Real.exp_add _ _).symm
  have key : Real.exp (|x| + |x|) ≤ Real.exp (2 * x) + Real.exp (-2 * x) := by
    rcases abs_choice x with h | h
    · rw [h, show x + x = 2 * x by ring]
      have := Real.exp_pos (-2 * x)
      linarith
    · rw [h, show -x + -x = -2 * x by ring]
      have := Real.exp_pos (2 * x)
      linarith
  rw [sq]
  linarith [h1, h2, key]

private lemma caSq_of_dom {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (K : ℝ)
    (hf : AEStronglyMeasurable (fun y => f y ^ 2) μ) (hg : Integrable g μ)
    (hle : ∀ y, f y ^ 2 ≤ g y) (hK : ∫ y, g y ∂μ ≤ K) : caSq μ f K := by
  unfold caSq
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hg hf (ae_of_all _ fun y => ?_)
    show ‖f y ^ 2‖ ≤ g y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle y
  · exact (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hg
      (ae_of_all _ hle)).trans hK

public theorem caCoordinate : Parisi.caCoordinateStatement := by
  unfold Parisi.caCoordinateStatement Parisi.caCoord Parisi.caBoth
  intro hR
  unfold Parisi.caRatioStatement at hR
  intro m μ v hE h i
  unfold Parisi.caExps at hE

  have hcont : Continuous (fun y : CaVec m => caU h (y i)) := by
    unfold caU
    exact (Real.continuous_cosh.comp (continuous_const.add (continuous_apply i))).div_const _
  have hmeas : Measurable (fun y : CaVec m => caU h (y i)) := hcont.measurable
  have hpos : ∀ y : CaVec m, 0 < caU h (y i) :=
    fun y => lt_of_lt_of_le (Real.exp_pos _) (hR h (y i)).1

  obtain ⟨hI2, hB2⟩ := hE i 2
  obtain ⟨hIm2, hBm2⟩ := hE i (-2)
  have hg : Integrable (fun y : CaVec m => Real.exp (2 * y i) + Real.exp (-2 * y i)) μ :=
    hI2.add hIm2
  have e1 : Real.exp ((2:ℝ) ^ 2 * v / 2) = Real.exp (2 * v) := by
    congr 1; ring
  have e2 : Real.exp ((-2:ℝ) ^ 2 * v / 2) = Real.exp (2 * v) := by
    congr 1; ring
  have hgint : ∫ y, (Real.exp (2 * y i) + Real.exp (-2 * y i)) ∂μ ≤ caK v := by
    rw [integral_add hI2 hIm2]
    unfold caK
    have h3 := add_le_add hB2 hBm2
    rw [e1, e2] at h3
    linarith

  have hf2 : ∀ y : CaVec m, caU h (y i) ^ 2 ≤ Real.exp (2 * y i) + Real.exp (-2 * y i) :=
    fun y => sq_le_pair (y i) _ (hR h (y i)).1 (hR h (y i)).2
  have hinv2 : ∀ y : CaVec m, (caU h (y i))⁻¹ ^ 2 ≤ Real.exp (2 * y i) + Real.exp (-2 * y i) := by
    intro y
    have hl := (hR h (y i)).1
    have hu := (hR h (y i)).2
    have hp := hpos y
    apply sq_le_pair (y i) _
    · calc Real.exp (-|y i|) = (Real.exp |y i|)⁻¹ := Real.exp_neg _
        _ ≤ (caU h (y i))⁻¹ := inv_anti₀ hp hu
    · calc (caU h (y i))⁻¹ ≤ (Real.exp (-|y i|))⁻¹ := inv_anti₀ (Real.exp_pos _) hl
        _ = Real.exp |y i| := by rw [Real.exp_neg, inv_inv]
  refine ⟨hmeas, fun y => hpos y, ?_, ?_⟩
  · exact caSq_of_dom μ _ _ _ (hmeas.pow_const 2).aestronglyMeasurable hg hf2 hgint
  · exact caSq_of_dom μ _ _ _ (hmeas.inv.pow_const 2).aestronglyMeasurable hg hinv2 hgint

end Parisi.CavityApproximation.Proofs
