module
public import Parisi.SwapRemainder.Statements.Taylor
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Parisi.SwapRemainder.Proofs

open Set MeasureTheory

private theorem sr_uIcc_zero_one : uIcc (0:ℝ) 1 = Icc 0 1 :=
  Set.uIcc_of_le zero_le_one

private theorem sr_taylor_endpoint (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1)) :
    f 1 - (∑ j ∈ Finset.range (n + 1), iteratedDerivWithin j f (Icc 0 1) 0 / j.factorial) =
      ∫ θ in (0:ℝ)..1, ((1 - θ) ^ n / n.factorial) * iteratedDerivWithin (n + 1) f (Icc 0 1) θ := by
  have hf' : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc 0 1) := by
    rw [sr_uIcc_zero_one]
    exact hf
  have key := taylor_integral_remainder (f := f) (x := 1) (x₀ := 0) (n := n) hf'
  rw [sr_uIcc_zero_one, taylor_within_apply] at key
  have hsum : ∀ k : ℕ, ((k.factorial : ℝ)⁻¹ * (1 - 0 : ℝ) ^ k) • iteratedDerivWithin k f (Icc 0 1) 0
      = iteratedDerivWithin k f (Icc 0 1) 0 / k.factorial := by
    intro k
    rw [sub_zero, one_pow, mul_one, smul_eq_mul, div_eq_inv_mul]
  simp only [hsum] at key
  simpa only [smul_eq_mul] using key

public theorem SRTaylorIntegral : Parisi.SRTaylorIntegralStatement := by
  unfold Parisi.SRTaylorIntegralStatement
  intro m f _hm hf
  have h1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hf' : ContDiffOn ℝ (2 * m - 1 + 1 : ℕ) f (Icc 0 1) := by
    rw [h1]
    exact hf
  have key := sr_taylor_endpoint (2 * m - 1) f hf'
  rw [h1] at key
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [sr_uIcc_zero_one]
    unfold Parisi.sRIntegrand
    apply ContinuousOn.mul
    · exact (by fun_prop :
        Continuous fun θ : ℝ => (1 - θ) ^ (2 * m - 1) / ((2 * m - 1).factorial : ℝ)).continuousOn
    · exact ContDiffOn.continuousOn_iteratedDerivWithin hf le_rfl uniqueDiffOn_Icc_zero_one
  · exact key

end Parisi.SwapRemainder.Proofs
