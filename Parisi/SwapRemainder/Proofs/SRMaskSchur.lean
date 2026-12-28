module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

private lemma srSchur_row_sum {d : Dim} {L : Side} (h : Parisi.Spatial.Vec d L) (x : Torus d L) :
    ∑ y, h (y - x) = ∑ z, h z :=
  Equiv.sum_comp (Equiv.subRight x) h

private lemma srSchur_col_sum {d : Dim} {L : Side} (h : Parisi.Spatial.Vec d L) (y : Torus d L) :
    ∑ x, h (y - x) = ∑ z, h z :=
  Equiv.sum_comp (Equiv.subLeft y) h

private lemma srSchur_row_le {d : Dim} {L : Side} {E : Parisi.Spatial.Mat d L}
    {h : Parisi.Spatial.Vec d L} {t : ℝ}
    (hE : ∀ x y, |E x y| ≤ h (y - x)) (ht : ∑ z, h z ≤ t) (x : Torus d L) :
    ∑ y, |E x y| ≤ t :=
  calc ∑ y, |E x y| ≤ ∑ y, h (y - x) := Finset.sum_le_sum fun y _ => hE x y
    _ = ∑ z, h z := srSchur_row_sum h x
    _ ≤ t := ht

private lemma srSchur_col_le {d : Dim} {L : Side} {E : Parisi.Spatial.Mat d L}
    {h : Parisi.Spatial.Vec d L} {t : ℝ}
    (hE : ∀ x y, |E x y| ≤ h (y - x)) (ht : ∑ z, h z ≤ t) (y : Torus d L) :
    ∑ x, |E x y| ≤ t :=
  calc ∑ x, |E x y| ≤ ∑ x, h (y - x) := Finset.sum_le_sum fun x _ => hE x y
    _ = ∑ z, h z := srSchur_col_sum h y
    _ ≤ t := ht

private lemma srSchur_row_sq {d : Dim} {L : Side} {E : Parisi.Spatial.Mat d L}
    {h : Parisi.Spatial.Vec d L} {t : ℝ}
    (hE : ∀ x y, |E x y| ≤ h (y - x)) (ht : ∑ z, h z ≤ t)
    (v : Parisi.Spatial.Vec d L) (x : Torus d L) :
    (∑ y, E x y * v y) ^ 2 ≤ t * ∑ y, |E x y| * v y ^ 2 := by
  have hcs : (∑ y, E x y * v y) ^ 2 ≤ (∑ y, |E x y|) * ∑ y, |E x y| * v y ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun y _ => abs_nonneg (E x y))
      (fun y _ => mul_nonneg (abs_nonneg (E x y)) (sq_nonneg (v y)))
      (fun y _ => by
        have hk : (E x y * v y) ^ 2 = |E x y| * (|E x y| * v y ^ 2) := by
          rw [← mul_assoc, abs_mul_abs_self]
          ring
        exact hk.le)
  have hB : 0 ≤ ∑ y, |E x y| * v y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg (E x y)) (sq_nonneg (v y))
  exact le_trans hcs (mul_le_mul_of_nonneg_right (srSchur_row_le hE ht x) hB)

private lemma srSchur_opBound {d : Dim} {L : Side} (E : Parisi.Spatial.Mat d L)
    (h : Parisi.Spatial.Vec d L) (t : ℝ) (ht0 : 0 ≤ t) (ht : ∑ z, h z ≤ t)
    (hE : ∀ x y, |E x y| ≤ h (y - x)) :
    Parisi.Spatial.OpBound E t := by
  refine ⟨ht0, fun v => ?_⟩
  simp only [Parisi.Spatial.sizeSq, Parisi.Spatial.act]
  have hsum1 : ∑ x, (∑ y, E x y * v y) ^ 2 ≤ ∑ x, t * ∑ y, |E x y| * v y ^ 2 :=
    Finset.sum_le_sum fun x _ => srSchur_row_sq hE ht v x
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum1
  have hsum2 : ∑ y, ∑ x, |E x y| * v y ^ 2 ≤ ∑ y, t * v y ^ 2 := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (srSchur_col_le hE ht y) (sq_nonneg (v y))
  have hS : ∑ y, t * v y ^ 2 = t * ∑ y, v y ^ 2 := by
    rw [Finset.mul_sum]
  calc ∑ x, (∑ y, E x y * v y) ^ 2 ≤ t * ∑ y, ∑ x, |E x y| * v y ^ 2 := hsum1
    _ ≤ t * (t * ∑ y, v y ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hsum2 ht0
        rwa [hS] at hm
    _ = t ^ 2 * ∑ x, v x ^ 2 := by ring

public theorem SRMaskSchur : Parisi.SRMaskSchurStatement := by
  unfold Parisi.SRMaskSchurStatement
  intro d L E h t ht0 ht hE
  exact srSchur_opBound E h t ht0 ht hE

end Parisi.SwapRemainder.Proofs
