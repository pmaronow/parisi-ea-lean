module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open Parisi Parisi.Local Parisi.Branch

private lemma sqNorm_le_card_mul {n : ℕ} (y : Pairs n → ℝ) (C : ℝ)
    (hC : ∀ j, |y j| ≤ C) :
    sqNorm y ≤ (Fintype.card (Pairs n) : ℝ) * C ^ 2 := by
  have hsq : ∀ j, y j ^ 2 ≤ C ^ 2 := by
    intro j
    have h1 := abs_le.mp (hC j)
    nlinarith [h1.1, h1.2]
  calc sqNorm y = ∑ j, y j ^ 2 := rfl
    _ ≤ ∑ _j : Pairs n, C ^ 2 := Finset.sum_le_sum fun j _ => hsq j
    _ = (Fintype.card (Pairs n) : ℝ) * C ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma abs_sub_zero_le {n : ℕ} (d : Setup n) (y : Pairs n → ℝ) (C : ℝ)
    (hC : ∀ j, |y j| ≤ C) :
    |d.F y - d.F 0| ≤ d.L * Real.sqrt ((Fintype.card (Pairs n) : ℝ) * C ^ 2) := by
  have hX0 : 0 ≤ (Fintype.card (Pairs n) : ℝ) * C ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have ht : Real.sqrt ((Fintype.card (Pairs n) : ℝ) * C ^ 2) ^ 2
      = (Fintype.card (Pairs n) : ℝ) * C ^ 2 := Real.sq_sqrt hX0
  have ht0 : 0 ≤ Real.sqrt ((Fintype.card (Pairs n) : ℝ) * C ^ 2) :=
    Real.sqrt_nonneg _
  have h1 := d.hF y 0
  rw [sub_zero] at h1
  have h2 : (d.F y - d.F 0) ^ 2
      ≤ (d.L * Real.sqrt ((Fintype.card (Pairs n) : ℝ) * C ^ 2)) ^ 2 := by
    rw [mul_pow, ht]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (sqNorm_le_card_mul y C hC) (sq_nonneg _))
  have hL : 0 ≤ d.L := d.hL
  nlinarith [sq_abs (d.F y - d.F 0), abs_nonneg (d.F y - d.F 0), mul_nonneg hL ht0]

public theorem BranchCube : Parisi.BranchCubeStatement := by
  unfold Parisi.BranchCubeStatement
  intro n d
  unfold Setup.A
  have hA0 : 0 ≤ |d.F 0| + d.L * Real.sqrt ((Fintype.card (Pairs n) : ℝ) * d.C.val ^ 2) :=
    add_nonneg (abs_nonneg _) (mul_nonneg d.hL (Real.sqrt_nonneg _))
  refine ⟨hA0, fun y hy => ?_⟩
  have hsplit : |d.F y| ≤ |d.F 0| + |d.F y - d.F 0| := by
    calc |d.F y| = |d.F 0 + (d.F y - d.F 0)| := by congr 1; ring
      _ ≤ |d.F 0| + |d.F y - d.F 0| := abs_add_le _ _
  have hb := abs_sub_zero_le d y d.C.val hy
  linarith

end Parisi.Branch.Proofs
