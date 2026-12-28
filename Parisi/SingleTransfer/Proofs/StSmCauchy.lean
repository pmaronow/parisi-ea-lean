module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma lin_continuous {I : Type} [Fintype I] (v : I → ℝ) :
    Continuous (fun y : I → ℝ => Parisi.Local.lin v y) := by
  unfold Parisi.Local.lin
  fun_prop

private lemma cs_core {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => f y * g y) μ ∧
    (∫ y, f y * g y ∂μ) ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * (∫ y, g y ^ 2 ∂μ) := by
  have hT : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hint : Integrable (fun y => f y * g y) μ := hf.integrable_mul hg
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hg
  have hcs : ∫ y, ‖f y‖ * ‖g y‖ ∂μ ≤
      (∫ y, ‖f y‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫ y, ‖g y‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  have hfn : ∫ y, ‖f y‖ ^ (2 : ℝ) ∂μ = ∫ y, f y ^ 2 ∂μ := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hgn : ∫ y, ‖g y‖ ^ (2 : ℝ) ∂μ = ∫ y, g y ^ 2 ∂μ := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hfn, hgn, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hnorm : ‖∫ y, f y * g y ∂μ‖ ≤ ∫ y, ‖f y‖ * ‖g y‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have hsq : 0 ≤ ∫ y, f y ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
  have hsq2 : 0 ≤ ∫ y, g y ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
  have habs : |∫ y, f y * g y ∂μ| ≤ √(∫ y, f y ^ 2 ∂μ) * √(∫ y, g y ^ 2 ∂μ) := by
    rw [← Real.norm_eq_abs]
    exact hnorm.trans hcs
  refine ⟨hint, ?_⟩
  calc (∫ y, f y * g y ∂μ) ^ 2 = |∫ y, f y * g y ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ y, f y ^ 2 ∂μ) * √(∫ y, g y ^ 2 ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (∫ y, f y ^ 2 ∂μ) * (∫ y, g y ^ 2 ∂μ) := by
        rw [mul_pow, Real.sq_sqrt hsq, Real.sq_sqrt hsq2]

public theorem StSmCauchy : Parisi.StSmCauchyStatement := by
  intro I _ g v hg hg2 hlin2 hnorm
  have hf : MemLp (fun y : I → ℝ => Parisi.Local.lin v y) 2 (Parisi.iid I).toMeasure :=
    (memLp_two_iff_integrable_sq (lin_continuous v).measurable.aestronglyMeasurable).2 hlin2
  have hgm : MemLp g 2 (Parisi.iid I).toMeasure :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg2
  obtain ⟨h1, h2⟩ := cs_core (Parisi.iid I).toMeasure
    (fun y : I → ℝ => Parisi.Local.lin v y) g hf hgm
  have h2' : (∫ y, Parisi.Local.lin v y * g y ∂(Parisi.iid I).toMeasure) ^ 2 ≤
      (∫ y, Parisi.Local.lin v y ^ 2 ∂(Parisi.iid I).toMeasure) *
        (∫ y, g y ^ 2 ∂(Parisi.iid I).toMeasure) := h2
  refine ⟨h1, ?_⟩
  rw [hnorm] at h2'
  exact h2'

end Parisi.SingleTransfer.Proofs
