module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi

private lemma psgb_sq_three (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

private lemma psgb_energy_comb {I : Type} (M : Finset I) (u m n : I → ℝ) (a b : ℝ) :
    ∑ j ∈ M, (u j + a * m j + b * n j) ^ 2
      ≤ 3 * (∑ j ∈ M, u j ^ 2 + a ^ 2 * ∑ j ∈ M, m j ^ 2 + b ^ 2 * ∑ j ∈ M, n j ^ 2) := by
  have h1 : ∀ j ∈ M, (u j + a * m j + b * n j) ^ 2
      ≤ 3 * (u j ^ 2 + a ^ 2 * m j ^ 2 + b ^ 2 * n j ^ 2) := by
    intro j _
    have h := psgb_sq_three (u j) (a * m j) (b * n j)
    rw [mul_pow, mul_pow] at h
    exact h
  have h2 : ∑ j ∈ M, 3 * (u j ^ 2 + a ^ 2 * m j ^ 2 + b ^ 2 * n j ^ 2)
      = 3 * (∑ j ∈ M, u j ^ 2 + a ^ 2 * ∑ j ∈ M, m j ^ 2 + b ^ 2 * ∑ j ∈ M, n j ^ 2) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  exact (Finset.sum_le_sum h1).trans h2.le

private lemma psgb_abs_comb {I : Type} (M : Finset I) (σ τ : I → ℝ) (a b D : ℝ)
    (hσ : ∑ j ∈ M, |σ j| ≤ D) (hτ : ∑ j ∈ M, |τ j| ≤ D) :
    ∑ j ∈ M, |a * σ j + b * τ j| ≤ (|a| + |b|) * D := by
  have h1 : ∀ j ∈ M, |a * σ j + b * τ j| ≤ |a| * |σ j| + |b| * |τ j| := by
    intro j _
    calc |a * σ j + b * τ j| ≤ |a * σ j| + |b * τ j| := abs_add_le _ _
      _ = |a| * |σ j| + |b| * |τ j| := by rw [abs_mul, abs_mul]
  have h2 : ∑ j ∈ M, |a * σ j + b * τ j| ≤ ∑ j ∈ M, (|a| * |σ j| + |b| * |τ j|) :=
    Finset.sum_le_sum h1
  have h3 : ∑ j ∈ M, (|a| * |σ j| + |b| * |τ j|)
      = |a| * ∑ j ∈ M, |σ j| + |b| * ∑ j ∈ M, |τ j| := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have h4 : |a| * ∑ j ∈ M, |σ j| ≤ |a| * D := mul_le_mul_of_nonneg_left hσ (abs_nonneg a)
  have h5 : |b| * ∑ j ∈ M, |τ j| ≤ |b| * D := mul_le_mul_of_nonneg_left hτ (abs_nonneg b)
  have h6 : (|a| + |b|) * D = |a| * D + |b| * D := by ring
  linarith

public theorem PsGradientBound : Parisi.PsGradientBoundStatement := by
  unfold Parisi.PsGradientBoundStatement
  intro hM I S _ _ P M T D hvalid hcontrol z
  unfold Parisi.PsMomentBoundStatement at hM
  unfold PsBlock.valid at hvalid
  unfold PsBlock.control at hcontrol
  obtain ⟨hw, hv⟩ := hvalid
  obtain ⟨hT, hD, hab, hu, hA⟩ := hcontrol
  have hmw := hM I S P.A P.w M D hw hA z
  have hmv := hM I S P.A P.v M D hv hA z

  have hu' : ∑ j ∈ M, P.u j ^ 2 ≤ T ^ 2 * D := hu
  have hmw1 : ∑ j ∈ M, psMean P.A P.w z j ^ 2 ≤ D := hmw.1
  have hmv1 : ∑ j ∈ M, psMean P.A P.v z j ^ 2 ≤ D := hmv.1
  have hmw2 : P.a ^ 2 * ∑ j ∈ M, psMean P.A P.w z j ^ 2 ≤ P.a ^ 2 * D :=
    mul_le_mul_of_nonneg_left hmw1 (sq_nonneg _)
  have hmv2 : P.b ^ 2 * ∑ j ∈ M, psMean P.A P.v z j ^ 2 ≤ P.b ^ 2 * D :=
    mul_le_mul_of_nonneg_left hmv1 (sq_nonneg _)
  have hg0 : ∑ j ∈ M, (P.g z j) ^ 2
      ≤ 3 * (∑ j ∈ M, P.u j ^ 2 + P.a ^ 2 * ∑ j ∈ M, psMean P.A P.w z j ^ 2
          + P.b ^ 2 * ∑ j ∈ M, psMean P.A P.v z j ^ 2) :=
    psgb_energy_comb M P.u (psMean P.A P.w z) (psMean P.A P.v z) P.a P.b
  have hg1 : ∑ j ∈ M, (P.g z j) ^ 2 ≤ 3 * (T ^ 2 * D + P.a ^ 2 * D + P.b ^ 2 * D) := by
    linarith

  have hs : 0 ≤ |P.a| + |P.b| := by positivity
  have h2T : 0 ≤ 2 * T := by linarith
  have hprod : (|P.a| + |P.b|) * (|P.a| + |P.b|) ≤ (2 * T) * (2 * T) :=
    mul_le_mul hab hab hs h2T
  have hsq : P.a ^ 2 + P.b ^ 2 ≤ (|P.a| + |P.b|) * (|P.a| + |P.b|) := by
    nlinarith [sq_abs P.a, sq_abs P.b, mul_nonneg (abs_nonneg P.a) (abs_nonneg P.b)]
  have hab2 : P.a ^ 2 + P.b ^ 2 ≤ 4 * T ^ 2 := by nlinarith [hsq, hprod]
  have hab3 : (P.a ^ 2 + P.b ^ 2) * D ≤ 4 * T ^ 2 * D :=
    mul_le_mul_of_nonneg_right hab2 hD
  have hg2 : ∑ j ∈ M, (P.g z j) ^ 2 ≤ 15 * T ^ 2 * D := by
    have h7 : 3 * (T ^ 2 * D + P.a ^ 2 * D + P.b ^ 2 * D)
        = 3 * (T ^ 2 * D) + 3 * ((P.a ^ 2 + P.b ^ 2) * D) := by ring
    have h8 : 3 * (T ^ 2 * D) + 3 * ((P.a ^ 2 + P.b ^ 2) * D)
        ≤ 3 * (T ^ 2 * D) + 3 * (4 * T ^ 2 * D) := by linarith
    have h9 : 3 * (T ^ 2 * D) + 3 * (4 * T ^ 2 * D) = 15 * T ^ 2 * D := by ring
    linarith

  have hH0 : ∑ j ∈ M, |P.h z j| ≤ (|P.a| + |P.b|) * D :=
    psgb_abs_comb M (psVar P.A P.w z) (psVar P.A P.v z) P.a P.b D hmw.2 hmv.2
  have hH1 : (|P.a| + |P.b|) * D ≤ (2 * T) * D :=
    mul_le_mul_of_nonneg_right hab hD
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hTD : T * D ≤ T ^ 2 * D := mul_le_mul_of_nonneg_right hTT hD
  have hT2D : 0 ≤ T ^ 2 * D := mul_nonneg (sq_nonneg T) hD
  unfold psEnergy
  linarith

end Parisi.PinSeries.Proofs
