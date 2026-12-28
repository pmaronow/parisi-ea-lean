module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi

private theorem ppCov_zero_move {d : Dim} {L : Side} {n : ℕ}
    {Z : Parisi.Spatial.Field d L} (hZ : ppCov n Z)
    (σ : Parisi.Spatial.Config d L) (x : Torus d L) :
    Z (Parisi.Spatial.move σ x) 0 = Z σ x := by
  have h := hZ.2 σ x 0
  rw [add_zero] at h
  exact h

private theorem sum_abs_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x, |a x * b x|) ^ 2 ≤ (∑ x, a x ^ 2) * (∑ x, b x ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun x => |a x|) (fun x => |b x|)
  have e1 : ∑ x, |a x| * |b x| = ∑ x, |a x * b x| :=
    Finset.sum_congr rfl fun x _ => (abs_mul (a x) (b x)).symm
  have e2 : ∑ x, |a x| ^ 2 = ∑ x, a x ^ 2 :=
    Finset.sum_congr rfl fun x _ => sq_abs (a x)
  have e3 : ∑ x, |b x| ^ 2 = ∑ x, b x ^ 2 :=
    Finset.sum_congr rfl fun x _ => sq_abs (b x)
  rw [e1, e2, e3] at h
  exact h

private theorem le_of_sq_le_nonneg {s t : ℝ} (ht : 0 ≤ t) (h : s ^ 2 ≤ t ^ 2) : s ≤ t := by
  nlinarith

public theorem ppCauchy : Parisi.ppCauchyStatement := by
  intro d L X Y n hX hY hXe hYe σ
  have hXc : ∀ x, X (Parisi.Spatial.move σ x) 0 = X σ x :=
    fun x => ppCov_zero_move hX σ x
  have hYc : ∀ x, Y (Parisi.Spatial.move σ x) 0 = Y σ x :=
    fun x => ppCov_zero_move hY σ x
  have hN : (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold Parisi.mean
  simp only [hXc, hYc]
  rw [div_le_iff₀ hN]
  have hA : ∑ x, X σ x ^ 2 ≤ 1 * (Fintype.card (Torus d L) : ℝ) := hXe σ
  have hB : ∑ x, Y σ x ^ 2 ≤ 4 * (Fintype.card (Torus d L) : ℝ) := hYe σ
  have hBnn : 0 ≤ ∑ x, Y σ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hCS := sum_abs_mul_sq_le (fun x => X σ x) (fun x => Y σ x)
  have hprod : (∑ x, |X σ x * Y σ x|) ^ 2 ≤
      (1 * (Fintype.card (Torus d L) : ℝ)) *
        (4 * (Fintype.card (Torus d L) : ℝ)) :=
    le_trans hCS (mul_le_mul hA hB hBnn (by positivity))
  have ht : 0 ≤ 2 * (Fintype.card (Torus d L) : ℝ) := by positivity
  exact le_of_sq_le_nonneg ht (by nlinarith [hprod])

end Parisi.PinnedPairing.Proofs
