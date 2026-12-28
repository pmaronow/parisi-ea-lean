module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma regWord_norm_le (n : ℕ) (z : ℕ → ℂ) :
    ‖Parisi.regWord n z‖ ≤ (∑ j ∈ Finset.Ico 1 n, ‖z j‖) + (n : ℝ) * ‖z n‖ := by
  unfold Parisi.regWord
  have h1 := norm_sub_le (∑ j ∈ Finset.Ico 1 n, z j) ((n : ℂ) * z n)
  have h2 : ‖(n : ℂ) * z n‖ = (n : ℝ) * ‖z n‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have h3 := norm_sum_le (Finset.Ico 1 n) z
  rw [h2] at h1
  linarith

private lemma regWordIntegral_aux (X : Type) [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (M B : ℝ) (G : X → ℂ) (f : ℕ → X → ℂ)
    (hG : Parisi.regBounded G (2 * M)) (hB : 0 ≤ B)
    (hf : ∀ a, Integrable (f a) μ ∧ (∫ x, ‖f a x‖ ∂μ) ≤ B) :
    ‖∫ x, G x * Parisi.regWord n (fun a => f a x) ∂μ‖ ≤ 4 * n * M * B := by
  obtain ⟨-, hM, hGb⟩ := hG
  have hint : ∀ a, Integrable (fun x => ‖f a x‖) μ := fun a => (hf a).1.norm
  have hmaj : Integrable (fun x => 2 * M *
      ((∑ j ∈ Finset.Ico 1 n, ‖f j x‖) + (n : ℝ) * ‖f n x‖)) μ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.add ?_ ?_
    · exact integrable_finsetSum _ (fun j _ => hint j)
    · exact (hint n).const_mul _
  have hpt : ∀ x, ‖G x * Parisi.regWord n (fun a => f a x)‖ ≤
      2 * M * ((∑ j ∈ Finset.Ico 1 n, ‖f j x‖) + (n : ℝ) * ‖f n x‖) := by
    intro x
    rw [norm_mul]
    have h1 : ‖G x‖ ≤ 2 * M := hGb x
    have h2 := regWord_norm_le n (fun a => f a x)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
  have hbound := norm_integral_le_of_norm_le hmaj (ae_of_all μ hpt)
  have hsplit : ∫ x, 2 * M *
      ((∑ j ∈ Finset.Ico 1 n, ‖f j x‖) + (n : ℝ) * ‖f n x‖) ∂μ
      = 2 * M * ((∑ j ∈ Finset.Ico 1 n, ∫ x, ‖f j x‖ ∂μ)
          + (n : ℝ) * ∫ x, ‖f n x‖ ∂μ) := by
    rw [integral_const_mul,
      integral_add (integrable_finsetSum _ (fun j _ => hint j)) ((hint n).const_mul _),
      integral_finsetSum _ (fun j _ => hint j), integral_const_mul]
  have hsum : (∑ j ∈ Finset.Ico 1 n, ∫ x, ‖f j x‖ ∂μ) ≤ (n : ℝ) * B := by
    have h1 : ∑ j ∈ Finset.Ico 1 n, ∫ x, ‖f j x‖ ∂μ ≤ ∑ j ∈ Finset.Ico 1 n, B :=
      Finset.sum_le_sum (fun j _ => (hf j).2)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hB)
  have hlast : (n : ℝ) * ∫ x, ‖f n x‖ ∂μ ≤ (n : ℝ) * B :=
    mul_le_mul_of_nonneg_left (hf n).2 (Nat.cast_nonneg n)
  have hinner : (∑ j ∈ Finset.Ico 1 n, ∫ x, ‖f j x‖ ∂μ)
      + (n : ℝ) * ∫ x, ‖f n x‖ ∂μ ≤ 2 * (n : ℝ) * B := by
    linarith
  calc ‖∫ x, G x * Parisi.regWord n (fun a => f a x) ∂μ‖
      ≤ ∫ x, 2 * M * ((∑ j ∈ Finset.Ico 1 n, ‖f j x‖) + (n : ℝ) * ‖f n x‖) ∂μ := hbound
    _ = 2 * M * ((∑ j ∈ Finset.Ico 1 n, ∫ x, ‖f j x‖ ∂μ)
          + (n : ℝ) * ∫ x, ‖f n x‖ ∂μ) := hsplit
    _ ≤ 2 * M * (2 * (n : ℝ) * B) := mul_le_mul_of_nonneg_left hinner (by linarith)
    _ = 4 * n * M * B := by ring

public theorem RegWordIntegral : Parisi.RegWordIntegralStatement := by
  intro X _ μ n M B G f hG hB hf
  exact regWordIntegral_aux X μ n M B G f hG hB hf

end Parisi.Regression.Proofs
