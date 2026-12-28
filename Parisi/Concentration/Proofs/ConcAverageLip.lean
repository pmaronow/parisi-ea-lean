module
public import Parisi.Concentration.Statements.Smoothing

namespace Parisi.Concentration.Proofs

open MeasureTheory Parisi Parisi.Local

private lemma concAvg_integrand_integrable {n : ℕ} {ρ u : (Fin n → ℝ) → ℝ}
    (hρc : Continuous ρ) (hρs : HasCompactSupport ρ) (hu : Continuous u) (x : Fin n → ℝ) :
    Integrable (fun y => ρ y * u (x - y)) := by
  have hc : Continuous (fun y => ρ y * u (x - y)) :=
    hρc.mul (hu.comp (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport (fun y => ρ y * u (x - y)) :=
    HasCompactSupport.mul_right (f' := fun y => u (x - y)) hρs
  exact hc.integrable_of_hasCompactSupport hcs

private lemma concAvg_translate_diff {n : ℕ} {u : (Fin n → ℝ) → ℝ} {L : ℝ}
    (hL : lip L u) (x z y : Fin n → ℝ) :
    |u (x - y) - u (z - y)| ≤ Real.sqrt (L ^ 2 * sqNorm (x - z)) := by
  apply Real.abs_le_sqrt
  have h : (u (x - y) - u (z - y)) ^ 2 ≤ L ^ 2 * sqNorm ((x - y) - (z - y)) :=
    hL (x - y) (z - y)
  rwa [sub_sub_sub_cancel_right] at h

private lemma sqNorm_nonneg' {n : ℕ} (v : Fin n → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma concAvg_diff_le_of_bound {n : ℕ} {ρ u : (Fin n → ℝ) → ℝ}
    (hρ : concKernel ρ) (hu : Continuous u) (x z : Fin n → ℝ) (B : ℝ)
    (hB : ∀ y, |u (x - y) - u (z - y)| ≤ B) :
    |concAverage ρ u x - concAverage ρ u z| ≤ B := by
  obtain ⟨hc, hcs, hnn, hint, hone⟩ := hρ
  have hsplit : concAverage ρ u x - concAverage ρ u z
      = ∫ y, (ρ y * u (x - y) - ρ y * u (z - y)) := by
    unfold concAverage
    rw [integral_sub (concAvg_integrand_integrable hc hcs hu x)
      (concAvg_integrand_integrable hc hcs hu z)]
  rw [hsplit]
  have hg : Integrable (fun y => ρ y * B) := hint.mul_const B
  have hae : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      ‖ρ y * u (x - y) - ρ y * u (z - y)‖ ≤ ρ y * B := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hnn y)]
    exact mul_le_mul_of_nonneg_left (hB y) (hnn y)
  have key := norm_integral_le_of_norm_le hg hae
  rw [integral_mul_const, hone, one_mul, Real.norm_eq_abs] at key
  exact key

private lemma concAvg_sq_le {n : ℕ} {ρ u : (Fin n → ℝ) → ℝ} {L : ℝ}
    (hρ : concKernel ρ) (hu : Continuous u) (hL : lip L u) (x z : Fin n → ℝ) :
    (concAverage ρ u x - concAverage ρ u z) ^ 2 ≤ L ^ 2 * sqNorm (x - z) := by
  have hS : 0 ≤ L ^ 2 * sqNorm (x - z) := mul_nonneg (sq_nonneg L) (sqNorm_nonneg' _)
  have hbound := concAvg_diff_le_of_bound hρ hu x z (Real.sqrt (L ^ 2 * sqNorm (x - z)))
    (fun y => concAvg_translate_diff hL x z y)
  have hsq : (concAverage ρ u x - concAverage ρ u z) ^ 2
      ≤ (Real.sqrt (L ^ 2 * sqNorm (x - z))) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hbound
  rw [Real.sq_sqrt hS] at hsq
  exact hsq

public theorem ConcAverageLip : Parisi.ConcAverageLipStatement := by
  intro n ρ u L hρ hu hL x z
  exact concAvg_sq_le hρ hu hL x z

end Parisi.Concentration.Proofs
