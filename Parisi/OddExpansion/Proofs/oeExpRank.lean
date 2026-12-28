module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private lemma oe_exp_neg_le (x : ℝ) (hx : 4 ≤ x) :
    Real.exp (-x) ≤ Real.exp (-(x/2)) * x^3 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-(x/2)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (1:ℝ) ≤ x^3 := one_le_pow₀ (by linarith)
  have h3 : 0 ≤ Real.exp (-(x/2)) := (Real.exp_pos _).le
  calc Real.exp (-x) ≤ Real.exp (-(x/2)) := h1
    _ = Real.exp (-(x/2)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(x/2)) * x^3 := mul_le_mul_of_nonneg_left h2 h3

private lemma oe_sqrt_bound (x : ℝ) (m : ℕ)
    (h : Real.log 2 + 2*((m:ℝ)+1)*x ≤ x^6/2) :
    Real.sqrt (2 * Real.exp (-x^6/2)) ≤ Real.exp (-((m:ℝ)+1)*x) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have h2 : (2:ℝ) * Real.exp (-x^6/2) = Real.exp (Real.log 2 + -x^6/2) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  have h3 : (Real.exp (-((m:ℝ)+1)*x))^2 = Real.exp (-2*((m:ℝ)+1)*x) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h2, h3]
  apply Real.exp_le_exp.mpr
  linarith

private lemma oe_core (x : ℝ) (m : ℕ) (hx : 4 ≤ x)
    (h : Real.log 2 + 2*((m:ℝ)+1)*x ≤ x^6/2) :
    Real.sqrt (2 * Real.exp (-x^6/2)) ≤
      Real.exp (-(x/2)) * x^3 * Real.exp (x * (-(m:ℝ))) := by
  have hA := oe_sqrt_bound x m h
  have hB : Real.exp (-((m:ℝ)+1)*x) = Real.exp (-x) * Real.exp (x * (-(m:ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hC := oe_exp_neg_le x hx
  calc Real.sqrt (2 * Real.exp (-x^6/2))
      ≤ Real.exp (-((m:ℝ)+1)*x) := hA
    _ = Real.exp (-x) * Real.exp (x * (-(m:ℝ))) := hB
    _ ≤ Real.exp (-(x/2)) * x^3 * Real.exp (x * (-(m:ℝ))) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

public theorem oeExpRank : Parisi.oeExpRankStatement := by
  unfold Parisi.oeExpRankStatement
  intro d m hlog hineq
  have hDpos : (0:ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  have hr : ∀ y : ℝ, Real.rpow (d.val : ℝ) y = Real.exp (Real.log (d.val : ℝ) * y) :=
    fun y => Real.rpow_def_of_pos hDpos y
  have hE : Parisi.Spatial.eta d * Real.rpow (d.val : ℝ) (-(m:ℝ)) =
      Real.exp (-(Real.log (d.val : ℝ)/2)) * (Real.log (d.val : ℝ))^3 *
        Real.exp (Real.log (d.val : ℝ) * (-(m:ℝ))) := by
    unfold Parisi.Spatial.eta
    rw [hr, hr, show Real.log (d.val : ℝ) * ((-1:ℝ)/2) = -(Real.log (d.val : ℝ)/2) by ring]
  rw [hE]
  exact oe_core (Real.log (d.val : ℝ)) m hlog hineq

end Parisi.OddExpansion.Proofs
