module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma memLp_two_of_integrable_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (h : Integrable (fun x => f x ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h

private lemma cauchy_schwarz_nonneg {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfL : MemLp f 2 μ := memLp_two_of_integrable_sq hf hf2
  have hgL : MemLp g 2 μ := memLp_two_of_integrable_sq hg hg2
  have hint : Integrable (fun x => f x * g x) μ := hfL.integrable_mul hgL
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfR : MemLp f (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hfL
  have hgR : MemLp g (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hgL
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall (fun x => hf0 x))
    (Filter.Eventually.of_forall (fun x => hg0 x)) hfR hgR
  simp only [Real.rpow_two] at key
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  exact ⟨hint, key⟩

public theorem PCGridCauchy : Parisi.PCGridCauchyStatement := by
  unfold Parisi.PCGridCauchyStatement Parisi.PC.gridCauchy
  intro X _ μ f g hf hg hf0 hg0 hf2 hg2
  exact cauchy_schwarz_nonneg μ f g hf hg hf0 hg0 hf2 hg2

end Parisi.PinCoefficients.Proofs
