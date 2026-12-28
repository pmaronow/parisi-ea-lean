module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma row_sq_le (M : Mat d L) (v : Vec d L) (z : Torus d L) :
    (∑ y, M z y * v y) ^ 2 ≤ (∑ y, |M z y|) * ∑ y, |M z y| * v y ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun y _ => abs_nonneg (M z y)) (fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
  intro y _
  have h : (M z y * v y) ^ 2 = M z y ^ 2 * v y ^ 2 := by ring
  rw [h, ← sq_abs (M z y)]
  exact le_of_eq (by ring)

private lemma sizeSq_act_le (M : Mat d L) (a : ℝ) (ha : 0 ≤ a)
    (hrow : ∀ z, ∑ y, |M z y| ≤ a) (hcol : ∀ y, ∑ z, |M z y| ≤ a) (v : Vec d L) :
    sizeSq (act M v) ≤ a ^ 2 * sizeSq v := by
  unfold sizeSq act
  have step1 : ∀ z, (∑ y, M z y * v y) ^ 2 ≤ a * ∑ y, |M z y| * v y ^ 2 := by
    intro z
    refine (row_sq_le M v z).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow z)
      (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have key : ∑ z, ∑ y, |M z y| * v y ^ 2 = ∑ y, (∑ z, |M z y|) * v y ^ 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  calc ∑ z, (∑ y, M z y * v y) ^ 2
      ≤ ∑ z, a * ∑ y, |M z y| * v y ^ 2 := Finset.sum_le_sum fun z _ => step1 z
    _ = a * ∑ z, ∑ y, |M z y| * v y ^ 2 := by rw [Finset.mul_sum]
    _ = a * ∑ y, (∑ z, |M z y|) * v y ^ 2 := by rw [key]
    _ ≤ a * ∑ y, a * v y ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) ha
    _ = a ^ 2 * ∑ y, v y ^ 2 := by rw [← Finset.mul_sum]; ring

public theorem csSchur : Parisi.csSchurStatement := by
  intro d L M a ha hs
  unfold sumsBound at hs
  obtain ⟨hrow, hcol⟩ := hs
  unfold OpBound
  exact ⟨ha, fun v => sizeSq_act_le M a ha hrow hcol v⟩

end Parisi.ColumnSwap.Proofs
