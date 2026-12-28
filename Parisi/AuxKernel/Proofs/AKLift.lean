module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

private lemma aklift_dom {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) : Integrable (fun z => 1 + f z) μ :=
  (integrable_const (1 : ℝ)).add hf

private lemma aklift_integral_one_add {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) :
    ∫ z, (1 + f z) ∂μ = 1 + ∫ z, f z ∂μ := by
  rw [integral_add (integrable_const (1 : ℝ)) hf]
  simp

public theorem AKLift : Parisi.AKLiftStatement := by
  intro X _ μ _ Z q V hZ hZpos hbound n C hI1 hI2 hm1 hm2

  have hsplit : ∀ᵐ z ∂μ, Real.rpow (Z z) q ≤
      1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹) :=
    hZpos.mono fun z hz => hbound (Z z) hz
  have hpos : ∀ᵐ z ∂μ, 0 ≤ Z z := hZpos.mono fun z hz => hz.le
  have hmeas : Measurable (fun z => Real.rpow (Z z) q) := hZ.pow_const q

  by_cases hq : 0 ≤ q
  · have hdom : Integrable (fun z => 1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) μ := by
      have e : (fun z => 1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹))
          = fun z => 1 + Z z ^ n := by
        funext z
        simp only [hq, ↓reduceIte]
      rw [e]
      exact aklift_dom hI1
    have hint : Integrable (fun z => Real.rpow (Z z) q) μ := by
      refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
      filter_upwards [hpos, hsplit] with z h0 h1
      simp only [Real.norm_eq_abs]
      have hnn : 0 ≤ Real.rpow (Z z) q := Real.rpow_nonneg h0 q
      rw [abs_of_nonneg hnn]
      exact h1
    have hmono : ∫ z, Real.rpow (Z z) q ∂μ ≤
        ∫ z, (1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) ∂μ :=
      integral_mono_ae hint hdom hsplit
    have hrw : ∫ z, (1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) ∂μ
        = 1 + ∫ z, Z z ^ n ∂μ := by
      simp only [hq, ↓reduceIte]
      exact aklift_integral_one_add hI1
    have hle : ∫ z, Real.rpow (Z z) q ∂μ ≤ 1 + C := by
      rw [hrw] at hmono
      linarith
    unfold AKBoundedMoment
    exact ⟨hint, hle⟩
  · have hq' : ¬ 0 ≤ q := hq
    have hdom : Integrable (fun z => 1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) μ := by
      have e : (fun z => 1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹))
          = fun z => 1 + (Z z ^ n)⁻¹ := by
        funext z
        simp only [hq', ↓reduceIte]
      rw [e]
      exact aklift_dom hI2
    have hint : Integrable (fun z => Real.rpow (Z z) q) μ := by
      refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
      filter_upwards [hpos, hsplit] with z h0 h1
      simp only [Real.norm_eq_abs]
      have hnn : 0 ≤ Real.rpow (Z z) q := Real.rpow_nonneg h0 q
      rw [abs_of_nonneg hnn]
      exact h1
    have hmono : ∫ z, Real.rpow (Z z) q ∂μ ≤
        ∫ z, (1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) ∂μ :=
      integral_mono_ae hint hdom hsplit
    have hrw : ∫ z, (1 + (if 0 ≤ q then Z z ^ n else (Z z ^ n)⁻¹)) ∂μ
        = 1 + ∫ z, (Z z ^ n)⁻¹ ∂μ := by
      simp only [hq', ↓reduceIte]
      exact aklift_integral_one_add hI2
    have hle : ∫ z, Real.rpow (Z z) q ∂μ ≤ 1 + C := by
      rw [hrw] at hmono
      linarith
    unfold AKBoundedMoment
    exact ⟨hint, hle⟩

end Parisi.AuxKernel.Proofs
