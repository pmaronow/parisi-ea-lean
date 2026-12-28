module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open Finset

private lemma pcMomGauss_sum_le (I : Type) [Fintype I] (S : Finset I) (a : I → ℝ) (K : ℝ)
    (hsupp : ∀ c, c ∉ S → a c = 0) (hbd : ∀ c, a c ^ 2 ≤ K) :
    (∑ c, a c ^ 2) ≤ (S.card : ℝ) * K := by
  have h1 : ∑ c ∈ S, a c ^ 2 = ∑ c, a c ^ 2 :=
    Finset.sum_subset (Finset.subset_univ S) (fun c _ hc => by simp [hsupp c hc])
  have h2 : ∑ c ∈ S, a c ^ 2 ≤ ∑ _c ∈ S, K :=
    Finset.sum_le_sum (fun c _ => hbd c)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  rw [← h1]
  exact h2

private lemma pcMomGauss_cancel (t : ℝ) (d : ℕ) (b : ℕ) (hd : 0 < d) :
    (2 * (d : ℝ) * (b : ℝ)) * (4 * t / (2 * (d : ℝ))) = 4 * t * (b : ℝ) := by
  have hdne : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact ne_of_gt this
  field_simp

public theorem PCMomGaussian : Parisi.PCMomGaussianStatement := by
  intro I _ S a t d b ht hcard hsupp hbd
  have hK : (0 : ℝ) ≤ 4 * t / (2 * (d.val : ℝ)) :=
    div_nonneg (by linarith) (by positivity)
  have hsum := pcMomGauss_sum_le I S a (4 * t / (2 * (d.val : ℝ))) hsupp hbd
  rcases Nat.eq_zero_or_pos d.val with h0 | hpos
  · have hz : (4 * t / (2 * (d.val : ℝ))) = 0 := by
      rw [h0]
      simp
    rw [hz, mul_zero] at hsum
    have hnn : (0 : ℝ) ≤ 4 * t * (b : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) ht.le) (Nat.cast_nonneg b)
    linarith
  · have hcardR : (S.card : ℝ) ≤ 2 * (d.val : ℝ) * (b : ℝ) := by
      exact_mod_cast hcard
    have hstep := mul_le_mul_of_nonneg_right hcardR hK
    rw [pcMomGauss_cancel t d.val b hpos] at hstep
    exact hsum.trans hstep

end Parisi.PinCoefficients.Proofs
