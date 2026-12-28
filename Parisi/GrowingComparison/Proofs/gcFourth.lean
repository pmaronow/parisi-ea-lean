module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial

private lemma one_le_dim_real (d : Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h : (1 : ℕ) ≤ d.val := d.pos
  exact_mod_cast h

private lemma budget_four_eq (d : Dim) (C : ℝ) (m : ℕ) :
    budget d (4 * C) m = budget d C m ^ 4 := by
  have hd0 : (0 : ℝ) ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have hexp : 4 * C / (m : ℝ) = (C / (m : ℝ)) * ((4 : ℕ) : ℝ) := by
    push_cast
    ring
  unfold budget
  rw [hexp]
  calc Real.rpow (d.val : ℝ) ((C / (m : ℝ)) * ((4 : ℕ) : ℝ))
      = (Real.rpow (d.val : ℝ) (C / (m : ℝ))) ^ ((4 : ℕ) : ℝ) := Real.rpow_mul hd0 _ _
    _ = (Real.rpow (d.val : ℝ) (C / (m : ℝ))) ^ (4 : ℕ) := Real.rpow_natCast _ _

private lemma budget_exponent_le (d : Dim) (C : ℝ) (m : ℕ) (hm : (4 : ℝ) ≤ (m : ℝ))
    (hC : 0 < C) : budget d (4 * C) m ≤ Real.rpow d.val (3 * C) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hexp : 4 * C / (m : ℝ) ≤ 3 * C := by
    rw [div_le_iff₀ hmpos]
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hm)]
  unfold budget
  exact Real.rpow_le_rpow_of_exponent_le (one_le_dim_real d) hexp

public theorem gcFourth : Parisi.gcFourthStatement := by
  intro d p m C hm hC hK
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd1 := one_le_dim_real d
  have hdpos : (0 : ℝ) < (d.val : ℝ) := by linarith
  have hK0 : 0 ≤ budget d C m := by linarith
  have h36 : (36 : ℝ) ≤ budget d C m := by linarith
  have h101 : (101 : ℝ) ≤ budget d C m := by linarith
  have hK4 : budget d (4 * C) m = budget d C m ^ 4 := budget_four_eq d C m
  have hle : budget d (4 * C) m ≤ Real.rpow d.val (3 * C) := budget_exponent_le d C m hm4 hC
  constructor
  · rw [hK4]
    nlinarith [mul_le_mul_of_nonneg_left h36 (pow_nonneg hK0 3), pow_nonneg hK0 3]
  · have hA : 0 ≤ Real.rpow d.val (C - (p : ℝ)) := Real.rpow_nonneg hdpos.le _
    have hsplit : Real.rpow d.val (4 * C - (p : ℝ))
        = Real.rpow d.val (C - (p : ℝ)) * Real.rpow d.val (3 * C) := by
      have h := Real.rpow_add hdpos (C - (p : ℝ)) (3 * C)
      rw [show 4 * C - (p : ℝ) = (C - (p : ℝ)) + 3 * C by ring]
      exact h
    have h101' : 101 * budget d C m ^ 3 ≤ Real.rpow d.val (3 * C) := by
      have h1 : 101 * budget d C m ^ 3 ≤ budget d C m ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_left h101 (pow_nonneg hK0 3), pow_nonneg hK0 3]
      have h2 : budget d C m ^ 4 ≤ Real.rpow d.val (3 * C) := by
        rw [← hK4]
        exact hle
      exact h1.trans h2
    unfold gcError
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h101' hA]

end Parisi.GrowingComparison.Proofs
