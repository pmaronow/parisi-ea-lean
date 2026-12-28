module
public import Parisi.SwapRemainder.Statements.Taylor

namespace Parisi.SwapRemainder.Proofs

private lemma sr_factor_abs_le (k : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    |(1 - θ) ^ k / ((k.factorial : ℕ) : ℝ)| ≤ 1 := by
  have h0 : 0 ≤ 1 - θ := by linarith [hθ.2]
  have h1 : 1 - θ ≤ 1 := by linarith [hθ.1]
  have hpow : |(1 - θ) ^ k| ≤ 1 := by
    rw [abs_pow, abs_of_nonneg h0]
    exact pow_le_one₀ h0 h1
  have hfac : (1 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hpos : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) := by linarith
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (hpow.trans hfac)

private lemma sr_integrand_norm_le (m : ℕ) (f : ℝ → ℝ) (M : ℝ)
    (hbd : ∀ θ ∈ Set.Icc (0:ℝ) 1, |iteratedDerivWithin (2*m) f (Set.Icc 0 1) θ| ≤ M)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    ‖Parisi.sRIntegrand m f θ‖ ≤ M := by
  unfold Parisi.sRIntegrand
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := sr_factor_abs_le (2*m-1) θ hθ
  have h2 := hbd θ hθ
  calc |(1 - θ) ^ (2*m-1) / (((2*m-1).factorial : ℕ) : ℝ)|
        * |iteratedDerivWithin (2*m) f (Set.Icc 0 1) θ|
      ≤ 1 * M := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = M := one_mul M

public theorem SRTaylorKernel : Parisi.SRTaylorKernelStatement := by
  unfold Parisi.SRTaylorKernelStatement
  intro m f M _ hbd
  have hsub : Set.uIoc (0:ℝ) 1 ⊆ Set.Icc (0:ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.Ioc_subset_Icc_self
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖Parisi.sRIntegrand m f x‖ ≤ M :=
    fun x hx => sr_integrand_norm_le m f M hbd x (hsub hx)
  have key := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at key
  exact key

end Parisi.SwapRemainder.Proofs
