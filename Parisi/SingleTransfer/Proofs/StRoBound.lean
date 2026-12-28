module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

private lemma stRo_term_bound (P g v B : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hg : |g| ≤ B) : |P * (g * v)| ≤ B * |v| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hP0]
  have h2 : 0 ≤ |g| * |v| := mul_nonneg (abs_nonneg g) (abs_nonneg v)
  have h1 : |g| * |v| ≤ B * |v| := mul_le_mul_of_nonneg_right hg (abs_nonneg v)
  have h3 : P * (|g| * |v|) ≤ 1 * (|g| * |v|) := mul_le_mul_of_nonneg_right hP1 h2
  linarith

private lemma stRo_weight_bound (P v : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    |P * v| ≤ |v| := by
  rw [abs_mul, abs_of_nonneg hP0]
  exact mul_le_of_le_one_left (abs_nonneg _) hP1

public theorem StRoBound : Parisi.StRoBoundStatement := by
  intro d L P g v B hP hg
  obtain ⟨hpos, hsum⟩ := hP
  have hP0 : ∀ σ, 0 ≤ P σ := fun σ => (hpos σ).le
  have hP1 : ∀ σ, P σ ≤ 1 := by
    intro σ
    have h := Finset.single_le_sum (f := P) (fun τ _ => (hpos τ).le) (Finset.mem_univ σ)
    linarith

  have hB : 0 ≤ B := by
    have hne : (Finset.univ : Finset (Parisi.ST.X d L)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    obtain ⟨σ0, -⟩ := hne
    exact le_trans (abs_nonneg _) (hg σ0)

  have hmg : |∑ σ, P σ * g σ| ≤ B := by
    calc |∑ σ, P σ * g σ| ≤ ∑ σ, |P σ * g σ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, P σ * B := Finset.sum_le_sum fun σ _ => by
            rw [abs_mul, abs_of_nonneg (hP0 σ)]
            exact mul_le_mul_of_nonneg_left (hg σ) (hP0 σ)
      _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

  have hmgv : |∑ σ, P σ * (g σ * v σ)| ≤ B * ∑ σ, |v σ| := by
    calc |∑ σ, P σ * (g σ * v σ)| ≤ ∑ σ, |P σ * (g σ * v σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, B * |v σ| := Finset.sum_le_sum fun σ _ =>
            stRo_term_bound (P σ) (g σ) (v σ) B (hP0 σ) (hP1 σ) (hg σ)
      _ = B * ∑ σ, |v σ| := by rw [Finset.mul_sum]

  have hmv : |∑ σ, P σ * v σ| ≤ ∑ σ, |v σ| := by
    calc |∑ σ, P σ * v σ| ≤ ∑ σ, |P σ * v σ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, |v σ| := Finset.sum_le_sum fun σ _ =>
            stRo_weight_bound (P σ) (v σ) (hP0 σ) (hP1 σ)

  have hprod : |(∑ σ, P σ * g σ) * ∑ σ, P σ * v σ| ≤ B * ∑ σ, |v σ| := by
    rw [abs_mul]
    exact mul_le_mul hmg hmv (abs_nonneg _) hB
  have key : |∑ σ, P σ * (g σ * v σ) - (∑ σ, P σ * g σ) * ∑ σ, P σ * v σ|
      ≤ 2 * B * ∑ σ, |v σ| := by
    obtain ⟨h1a, h1b⟩ := abs_le.mp hmgv
    obtain ⟨h2a, h2b⟩ := abs_le.mp hprod
    apply abs_le.mpr
    constructor <;> linarith
  exact key

end Parisi.SingleTransfer.Proofs
