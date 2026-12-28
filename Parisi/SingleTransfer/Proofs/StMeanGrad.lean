module
public import Parisi.SingleTransfer.Statements.Orbit
import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff

private lemma mean_eq_sum_inv {J : Type} [Fintype J] (a : J → ℝ) :
    Parisi.mean a = ∑ j, (Fintype.card J : ℝ)⁻¹ * a j := by
  simp only [Parisi.mean, div_eq_inv_mul, Finset.mul_sum]

private lemma mean_fun_eq {I J : Type} [Fintype J] (g : J → (I → ℝ) → ℝ) :
    (fun v => Parisi.mean fun j => g j v) =
      fun v => ∑ j, (Fintype.card J : ℝ)⁻¹ * g j v :=
  funext fun v => mean_eq_sum_inv fun j => g j v

private lemma fderiv_mean_apply {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (g : J → (I → ℝ) → ℝ) (w : I → ℝ) (hg : ∀ j, ContDiff ℝ ∞ (g j)) (i : I) :
    fderiv ℝ (fun v => Parisi.mean fun j => g j v) w (Pi.single i 1) =
      (Fintype.card J : ℝ)⁻¹ * ∑ j, fderiv ℝ (g j) w (Pi.single i 1) := by
  have hdiff : ∀ j ∈ (Finset.univ : Finset J),
      DifferentiableAt ℝ (fun v => (Fintype.card J : ℝ)⁻¹ * g j v) w := fun j _ =>
    ((hg j).differentiable (by simp) w).const_mul _
  rw [mean_fun_eq g, fderiv_fun_sum hdiff, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_const_mul ((hg j).differentiable (by simp) w), smul_apply, smul_eq_mul]

private lemma energy_mean_le {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (g : J → (I → ℝ) → ℝ) (u : J → ℝ) (w : I → ℝ)
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) (hu : ∀ j, Parisi.Local.energyGrad (g j) w ≤ u j) :
    Parisi.Local.energyGrad (fun v => Parisi.mean fun j => g j v) w ≤ Parisi.mean u := by
  have hpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card J : ℝ) ≠ 0 := ne_of_gt hpos
  have hcn : ((Fintype.card J : ℝ)⁻¹) ^ 2 * (Fintype.card J : ℝ) = (Fintype.card J : ℝ)⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  have key : ∀ i : I,
      ((Fintype.card J : ℝ)⁻¹ * ∑ j, fderiv ℝ (g j) w (Pi.single i 1)) ^ 2 ≤
        ((Fintype.card J : ℝ)⁻¹) ^ 2 *
          ((Fintype.card J : ℝ) * ∑ j, (fderiv ℝ (g j) w (Pi.single i 1)) ^ 2) := by
    intro i
    have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J))
      (f := fun j => fderiv ℝ (g j) w (Pi.single i 1))
    rw [Finset.card_univ] at hcs
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  unfold Parisi.Local.energyGrad
  simp only [fderiv_mean_apply g w hg]
  calc ∑ i, ((Fintype.card J : ℝ)⁻¹ * ∑ j, fderiv ℝ (g j) w (Pi.single i 1)) ^ 2
      ≤ ∑ i, ((Fintype.card J : ℝ)⁻¹) ^ 2 *
          ((Fintype.card J : ℝ) * ∑ j, (fderiv ℝ (g j) w (Pi.single i 1)) ^ 2) :=
        Finset.sum_le_sum fun i _ => key i
    _ = ((Fintype.card J : ℝ)⁻¹) ^ 2 * (Fintype.card J : ℝ) *
          ∑ i, ∑ j, (fderiv ℝ (g j) w (Pi.single i 1)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = (Fintype.card J : ℝ)⁻¹ * ∑ j, Parisi.Local.energyGrad (g j) w := by
        unfold Parisi.Local.energyGrad
        rw [hcn, Finset.sum_comm]
    _ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ j, u j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hu j) (by positivity)
    _ = Parisi.mean u := by
        rw [mean_eq_sum_inv, Finset.mul_sum]

public theorem StMeanGrad : Parisi.StMeanGradStatement := by
  unfold Parisi.StMeanGradStatement
  intro I J _ _ _ _ g u w hg
  refine ⟨?_, energy_mean_le g u w (fun j => (hg j).1) (fun j => (hg j).2)⟩
  rw [mean_fun_eq g]
  exact ContDiff.sum fun j _ => contDiff_const.mul (hg j).1

end Parisi.SingleTransfer.Proofs
