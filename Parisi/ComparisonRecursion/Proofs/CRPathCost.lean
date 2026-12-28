module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial Parisi.Contracts

private theorem crPathCost_real (U Q r m : ℝ) (hU : 16 ≤ U) (hs : 2 * m ≤ U)
    (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hrQ : r ≤ Q) :
    0 ≤ U ^ 5 * Q ∧ 0 ≤ 2 * (U ^ 6 * r) ∧
      2 * (U ^ 6 * r) + 2 * m * (U ^ 5 * Q) ≤ U ^ 8 * Q := by
  have hU0 : 0 ≤ U := by linarith
  have hU5 : 0 ≤ U ^ 5 := pow_nonneg hU0 5
  have hU6 : 0 ≤ U ^ 6 := pow_nonneg hU0 6
  have hQ5 : 0 ≤ U ^ 5 * Q := mul_nonneg hU5 hQ
  have h1 : 0 ≤ 2 * (U ^ 6 * r) := mul_nonneg (by norm_num) (mul_nonneg hU6 hr)
  have h2 : 2 * (U ^ 6 * r) ≤ 2 * (U ^ 6 * Q) := by
    have := mul_le_mul_of_nonneg_left hrQ hU6
    linarith
  have h3 : 2 * m * (U ^ 5 * Q) ≤ U * (U ^ 5 * Q) := mul_le_mul_of_nonneg_right hs hQ5
  have h4 : U * (U ^ 5 * Q) = U ^ 6 * Q := by ring
  have hU2 : 3 ≤ U ^ 2 := by nlinarith
  have h5 : (U ^ 6 * Q) * 3 ≤ (U ^ 6 * Q) * U ^ 2 :=
    mul_le_mul_of_nonneg_left hU2 (mul_nonneg hU6 hQ)
  have h6 : U ^ 8 * Q = (U ^ 6 * Q) * U ^ 2 := by ring
  refine ⟨hQ5, h1, ?_⟩
  linarith

private theorem crPathCost_dim (d : Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

public theorem CRPathCost : Parisi.CRPathCostStatement := by
  intro p d L B c A K m n v R hcase
  dsimp only
  have hb : CRBase p d L := hcase.data.base
  have hn : CRNumbers p d K m n v R := hcase.num
  have hK : (1 : ℝ) ≤ K := hcase.data.kpos
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdim : (1 : ℝ) ≤ (d.val : ℝ) := crPathCost_dim d
  have hU16 : (16 : ℝ) ≤ budget d K m := hn.base
  have hsteps : 2 * (m : ℝ) ≤ budget d K m := hn.steps
  obtain ⟨hdisc, -⟩ := hb.sup B
  have hD0 : 0 ≤ discrepancy p B (enlarge (c + 1) m n) (enlarge (c + 1) m v)
      (growRadius (c + 1) m R) := (hdisc _ _ _).2.1
  have hgs : 0 ≤ gSum p d L := add_nonneg (hb.grad .original) (hb.grad .auxiliary)
  have hH0 : 0 ≤ crH d K m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdpos : (0 : ℝ) ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have hdiv0 : 0 ≤ discrepancy p B (enlarge (c + 1) m n) (enlarge (c + 1) m v)
      (growRadius (c + 1) m R) / (d.val : ℝ) := div_nonneg hD0 hdpos
  have hQdef : crCharge p B (c + 1) K 1 m n v R =
      1 * gSum p d L + crH d K m +
        discrepancy p B (enlarge (c + 1) m n) (enlarge (c + 1) m v)
          (growRadius (c + 1) m R) / (d.val : ℝ) := rfl
  have hQ0 : 0 ≤ crCharge p B (c + 1) K 1 m n v R := by
    rw [hQdef]
    linarith
  have hHr : Real.rpow (d.val : ℝ) (-(m : ℝ)) ≤ crH d K m :=
    Real.rpow_le_rpow_of_exponent_le hdim (by linarith)
  have hrQ : Real.rpow (d.val : ℝ) (-(m : ℝ)) ≤ crCharge p B (c + 1) K 1 m n v R := by
    rw [hQdef]
    linarith
  have hr0 : 0 ≤ Real.rpow (d.val : ℝ) (-(m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨h1, h2, h3⟩ := crPathCost_real (budget d K m) (crCharge p B (c + 1) K 1 m n v R)
    (Real.rpow (d.val : ℝ) (-(m : ℝ))) (m : ℝ) hU16 hsteps hQ0 hr0 hrQ
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  refine ⟨h1, h2, ?_⟩
  rw [hcast]
  exact h3

end Parisi.ComparisonRecursion.Proofs
