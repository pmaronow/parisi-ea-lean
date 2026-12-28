module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

private lemma sign_sq_one (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma u_sq_one {V : Type} (σ : ℕ → Parisi.Spin V) (x : V) :
    Parisi.u σ 0 1 x ^ 2 = 1 := by
  unfold Parisi.u
  rw [mul_pow, sign_sq_one, sign_sq_one, one_mul]

private lemma sum_restrict_sq_le {ι : Type} [Fintype ι] (B : Finset ι) (v w : ι → ℝ)
    (hw : ∀ x, w x ^ 2 = 1) :
    (∑ y ∈ B, v y * w y) ^ 2 ≤ (B.card : ℝ) * ∑ y, v y ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq B v w
  have h2 : ∑ y ∈ B, w y ^ 2 = (B.card : ℝ) := by
    simp [hw]
  have h3 : ∑ y ∈ B, v y ^ 2 ≤ ∑ y, v y ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun i _ _ => sq_nonneg _)
  rw [h2] at h1
  have hc : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  calc (∑ y ∈ B, v y * w y) ^ 2 ≤ (∑ y ∈ B, v y ^ 2) * (B.card : ℝ) := h1
    _ ≤ (∑ y, v y ^ 2) * (B.card : ℝ) := mul_le_mul_of_nonneg_right h3 hc
    _ = (B.card : ℝ) * ∑ y, v y ^ 2 := mul_comm _ _

public theorem gcTruncate : Parisi.gcTruncateStatement := by
  intro d L v B σ
  have hsplit : ∑ y, v y * Parisi.u σ 0 1 y
      = ∑ y ∈ B, v y * Parisi.u σ 0 1 y + ∑ y ∈ Bᶜ, v y * Parisi.u σ 0 1 y :=
    (Finset.sum_add_sum_compl B (fun y => v y * Parisi.u σ 0 1 y)).symm
  have hd : (∑ y, v y * Parisi.u σ 0 1 y) - ∑ y ∈ Bᶜ, v y * Parisi.u σ 0 1 y
      = ∑ y ∈ B, v y * Parisi.u σ 0 1 y := by
    linarith [hsplit]
  rw [hd]
  exact sum_restrict_sq_le B v (fun y => Parisi.u σ 0 1 y) (fun y => u_sq_one σ y)

end Parisi.GrowingComparison.Proofs
