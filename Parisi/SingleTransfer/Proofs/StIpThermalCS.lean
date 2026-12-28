module
public import Parisi.SingleTransfer.Statements.Interpolation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory ProbabilityTheory

private lemma variance_le_sq_about {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (F : Ω → ℝ) (hF : MemLp F 2 ν) (a : ℝ) :
    ∫ x, (F x - ∫ y, F y ∂ν) ^ 2 ∂ν ≤ ∫ x, (F x - a) ^ 2 ∂ν := by
  have hm : AEStronglyMeasurable (fun x => F x - a) ν :=
    hF.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h1 : ProbabilityTheory.variance (fun x => F x - a) ν = ProbabilityTheory.variance F ν :=
    ProbabilityTheory.variance_sub_const hF.aestronglyMeasurable a
  have h2 : ProbabilityTheory.variance (fun x => F x - a) ν ≤ ∫ x, (F x - a) ^ 2 ∂ν :=
    ProbabilityTheory.variance_le_expectation_sq hm
  have h3 : ProbabilityTheory.variance F ν = ∫ x, (F x - ∫ y, F y ∂ν) ^ 2 ∂ν :=
    ProbabilityTheory.variance_eq_integral hF.aemeasurable
  rw [← h3, ← h1]
  exact h2

private lemma abs_covariance_le_sqrt_mul_sqrt {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (F T : Ω → ℝ) (hF : MemLp F 2 ν) (hT : MemLp T 2 ν) :
    |covariance F T ν| ≤
      Real.sqrt (∫ x, (F x - ∫ y, F y ∂ν) ^ 2 ∂ν) *
        Real.sqrt (∫ x, (T x - ∫ y, T y ∂ν) ^ 2 ∂ν) := by
  have hf : MemLp (fun x => F x - ∫ y, F y ∂ν) 2 ν := hF.sub (memLp_const _)
  have hg : MemLp (fun x => T x - ∫ y, T y ∂ν) 2 ν := hT.sub (memLp_const _)
  have hf' : MemLp (fun x => F x - ∫ y, F y ∂ν) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]; exact hf
  have hg' : MemLp (fun x => T x - ∫ y, T y ∂ν) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]; exact hg
  have h1 : |covariance F T ν| ≤
      ∫ x, ‖F x - ∫ y, F y ∂ν‖ * ‖T x - ∫ y, T y ∂ν‖ ∂ν := by
    unfold covariance
    refine le_trans abs_integral_le_integral_abs (le_of_eq ?_)
    simp only [abs_mul, Real.norm_eq_abs]
  have h2 : ∫ x, ‖F x - ∫ y, F y ∂ν‖ * ‖T x - ∫ y, T y ∂ν‖ ∂ν ≤
      (∫ x, ‖F x - ∫ y, F y ∂ν‖ ^ (2:ℝ) ∂ν) ^ (1 / (2:ℝ)) *
        (∫ x, ‖T x - ∫ y, T y ∂ν‖ ^ (2:ℝ) ∂ν) ^ (1 / (2:ℝ)) :=
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have e1 : ∫ x, ‖F x - ∫ y, F y ∂ν‖ ^ (2:ℝ) ∂ν = ∫ x, (F x - ∫ y, F y ∂ν) ^ 2 ∂ν := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have e2 : ∫ x, ‖T x - ∫ y, T y ∂ν‖ ^ (2:ℝ) ∂ν = ∫ x, (T x - ∫ y, T y ∂ν) ^ 2 ∂ν := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h2
  exact h1.trans h2

public theorem StIpThermalCS : Parisi.StIpThermalCSStatement := by
  unfold Parisi.StIpThermalCSStatement
  intro Ω mΩ ν hν F T a b hF hT
  have hcov : (∫ x, F x * T x ∂ν) - (∫ x, F x ∂ν) * (∫ x, T x ∂ν) =
      covariance F T ν :=
    (covariance_eq_sub hF hT).symm
  rw [hcov]
  refine (abs_covariance_le_sqrt_mul_sqrt ν F T hF hT).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (variance_le_sq_about ν F hF a))
    (Real.sqrt_le_sqrt (variance_le_sq_about ν T hT b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Parisi.SingleTransfer.Proofs
