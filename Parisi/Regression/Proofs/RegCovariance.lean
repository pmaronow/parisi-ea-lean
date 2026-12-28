module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

variable {C : Radius}

private theorem slope_sqNorm_eq (p : Parameters) (s : RegSite C) :
    sqNorm (regSlope p s) = ∑ j, regSlope p s (Sum.inl j) ^ 2 := by
  unfold sqNorm
  rw [Fintype.sum_sum_type]
  have h0 : ∀ e : Edge s.U, regSlope p s (Sum.inr e) ^ 2 = 0 := by
    intro e
    simp [regSlope]
  simp [h0]

private theorem abs_sign_mul_eq_one (a b : Bool) : |Parisi.sign a * Parisi.sign b| = 1 := by
  cases a <;> cases b <;> simp [Parisi.sign]

private theorem abs_u_eq_one {V : Type} (σ : ℕ → Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| = 1 :=
  abs_sign_mul_eq_one (σ i x) (σ j x)

private theorem cov_sub_eq (p : Parameters) (s : RegSite C) (τ : RegSample s.U) (a b : ℕ)
    (hsplit : ∀ j, regSD p s j ^ 2 + regSlope p s (Sum.inl j) ^ 2 = regV p s j) :
    regCov p s τ a b - p.t * regR s τ a b =
      -∑ j, regSlope p s (Sum.inl j) ^ 2 * Parisi.u τ a b j := by
  simp only [regCov, regR, Parisi.weighted]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : regSD p s j ^ 2 = p.t * regK s j - regSlope p s (Sum.inl j) ^ 2 := by
    have h := hsplit j
    unfold regV at h
    linarith
  rw [hj]
  ring

private theorem cov_abs_le (p : Parameters) (s : RegSite C) (τ : RegSample s.U) (a b : ℕ)
    (hsplit : ∀ j, regSD p s j ^ 2 + regSlope p s (Sum.inl j) ^ 2 = regV p s j) :
    |regCov p s τ a b - p.t * regR s τ a b| ≤ ∑ j, regSlope p s (Sum.inl j) ^ 2 := by
  rw [cov_sub_eq p s τ a b hsplit, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_u_eq_one, mul_one, abs_of_nonneg (sq_nonneg _)]

private theorem reg_cov_facts (p : Parameters) (s : RegSite C)
    (hrow : regRowFacts p s)
    (hsplit : ∀ j, regSD p s j ^ 2 + regSlope p s (Sum.inl j) ^ 2 = regV p s j)
    (hslope : sqNorm (regSlope p s) ≤ regD p * regB s) : regCovFacts p s := by
  have hsumV : ∑ j, regV p s j = p.t * regRow s := hrow.2.1
  have hS2 : ∑ j, regSlope p s (Sum.inl j) ^ 2 ≤ regD p * regB s := by
    rw [← slope_sqNorm_eq]
    exact hslope
  have hS0 : 0 ≤ ∑ j, regSlope p s (Sum.inl j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdiag : regDiag p s = p.t * regRow s - ∑ j, regSlope p s (Sum.inl j) ^ 2 := by
    unfold regDiag sqNorm
    rw [← hsumV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linarith [hsplit j]
  unfold regCovFacts
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold regDiag sqNorm
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · rw [hdiag]
    linarith
  · have h : regDiag p s - p.t * regRow s = -∑ j, regSlope p s (Sum.inl j) ^ 2 := by
      rw [hdiag]
      ring
    rw [h, abs_neg, abs_of_nonneg hS0]
    exact hS2
  · intro τ a b
    exact (cov_abs_le p s τ a b hsplit).trans hS2

public theorem RegCovariance : Parisi.RegCovarianceStatement := by
  unfold Parisi.RegCovarianceStatement
  intro p C s hrow hsplit hslope
  exact reg_cov_facts p s hrow hsplit hslope

end Parisi.Regression.Proofs
