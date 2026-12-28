module
public import Parisi.SingleTransfer.Statements.Orbit
public import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff

private theorem sparse_column_bound {J : Type} [Fintype J] (S : Finset J) (k : ℕ)
    (x : J → ℝ) (hS : S.card ≤ k) (hx : ∀ a, a ∉ S → x a = 0) :
    (∑ a, x a) ^ 2 ≤ (k : ℝ) * ∑ a, (x a) ^ 2 := by
  have h1 : ∑ a, x a = ∑ a ∈ S, x a :=
    (Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => hx a ha)).symm
  have h2 : ∑ a ∈ S, (x a) ^ 2 ≤ ∑ a, (x a) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun a _ _ => sq_nonneg _)
  have h3 : (S.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hS
  have h4 : 0 ≤ ∑ a ∈ S, (x a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc (∑ a, x a) ^ 2 = (∑ a ∈ S, x a) ^ 2 := by rw [h1]
    _ ≤ (S.card : ℝ) * ∑ a ∈ S, (x a) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (k : ℝ) * ∑ a ∈ S, (x a) ^ 2 := mul_le_mul_of_nonneg_right h3 h4
    _ ≤ (k : ℝ) * ∑ a, (x a) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)

public theorem StSparseSum : Parisi.StSparseSumStatement := by
  intro I J _ _ _ H k g u w hcard hzero hg
  have hdiff : ∀ a, DifferentiableAt ℝ (g a) w := fun a => (hg a).1.differentiable (by simp) w
  have hsumDiff : ∀ i, fderiv ℝ (fun v => ∑ a, g a v) w (Pi.single i 1)
      = ∑ a, fderiv ℝ (g a) w (Pi.single i 1) := by
    intro i
    rw [fderiv_fun_sum (fun a _ => hdiff a), sum_apply]
  refine ⟨ContDiff.sum fun a _ => (hg a).1, ?_⟩
  unfold Parisi.Local.energyGrad
  simp only [hsumDiff]
  calc ∑ i, (∑ a, fderiv ℝ (g a) w (Pi.single i 1)) ^ 2
      ≤ ∑ i, (k : ℝ) * ∑ a, (fderiv ℝ (g a) w (Pi.single i 1)) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          sparse_column_bound (H i) k _ (hcard i) (fun a ha => hzero a i ha)
    _ = (k : ℝ) * ∑ a, ∑ i, (fderiv ℝ (g a) w (Pi.single i 1)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (k : ℝ) * ∑ a, u a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hg a).2) (Nat.cast_nonneg k)

end Parisi.SingleTransfer.Proofs
