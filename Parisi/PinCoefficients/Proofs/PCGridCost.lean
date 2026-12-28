module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

private theorem sqrt_le_of_le_mul_self_aux (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ y * y) :
    Real.sqrt x ≤ y :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_mul_self hy).le

private theorem sqrt_sqrt_eq_rpow_quarter_aux (w : ℝ) (hw : 0 ≤ w) :
    Real.sqrt (Real.sqrt w) = w ^ (1/4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hw]
  norm_num

private theorem exp_four_mul_aux (a : ℝ) :
    Real.exp a * Real.exp a * (Real.exp a * Real.exp a) = Real.exp (4 * a) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem exponent_bound_aux (t γ B L s : ℝ)
    (hs : s ≤ B * L ^ 4 / (4 * γ)) :
    32 * t * B / γ + 14 * s ≤ 4 * (8 * t * B / γ + 7 * B * L ^ 4 / (8 * γ)) := by
  have e : 4 * (8 * t * B / γ + 7 * B * L ^ 4 / (8 * γ)) - (32 * t * B / γ + 14 * s)
      = 14 * (B * L ^ 4 / (4 * γ) - s) := by
    ring
  have h0 : 0 ≤ 14 * (B * L ^ 4 / (4 * γ) - s) := by
    have : 0 ≤ B * L ^ 4 / (4 * γ) - s := by linarith
    linarith
  linarith

private theorem nested_root_aux (w u s : ℝ) (c1 a : ℝ) (hw : 0 ≤ w)
    (hu : u ≤ Real.exp c1 * Real.exp c1) (hv : Real.exp (28 * s) ≤ Real.exp (14 * s) * Real.exp (14 * s))
    (hc : c1 + 14 * s ≤ 4 * a) :
    Real.sqrt (Real.sqrt w * Real.sqrt (Real.sqrt u * Real.sqrt (Real.exp (28 * s))))
      ≤ w ^ (1/4 : ℝ) * Real.exp a := by
  have hu1 : Real.sqrt u ≤ Real.exp c1 :=
    sqrt_le_of_le_mul_self_aux _ _ (Real.exp_pos _).le hu
  have hv1 : Real.sqrt (Real.exp (28 * s)) ≤ Real.exp (14 * s) :=
    sqrt_le_of_le_mul_self_aux _ _ (Real.exp_pos _).le hv
  have hX : Real.sqrt u * Real.sqrt (Real.exp (28 * s))
      ≤ Real.exp c1 * Real.exp (14 * s) :=
    mul_le_mul hu1 hv1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hE : Real.exp c1 * Real.exp (14 * s) ≤ Real.exp a * Real.exp a * (Real.exp a * Real.exp a) := by
    rw [exp_four_mul_aux]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hc
  have hsq : Real.sqrt (Real.sqrt u * Real.sqrt (Real.exp (28 * s)))
      ≤ Real.exp a * Real.exp a :=
    sqrt_le_of_le_mul_self_aux _ _ (by positivity) (hX.trans hE)
  calc Real.sqrt (Real.sqrt w * Real.sqrt (Real.sqrt u * Real.sqrt (Real.exp (28 * s))))
      ≤ Real.sqrt (Real.sqrt w * (Real.exp a * Real.exp a)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
    _ = Real.sqrt (Real.sqrt w) * Real.sqrt (Real.exp a * Real.exp a) :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
    _ = w ^ (1/4 : ℝ) * Real.exp a := by
        rw [sqrt_sqrt_eq_rpow_quarter_aux w hw, Real.sqrt_mul_self (Real.exp_pos _).le]

public theorem PCGridCost : Parisi.PCGridCostStatement := by
  unfold Parisi.PCGridCostStatement
  intro p d b w u v s hu hv hs hw
  subst hv
  unfold Parisi.PC.gridRoot Parisi.PC.gridCost
  have hu' : u ≤ Real.exp (32 * p.t * (b:ℝ) / p.γ) * Real.exp (32 * p.t * (b:ℝ) / p.γ) := by
    rw [← Real.exp_add]
    refine hu.trans (le_of_eq ?_)
    congr 1
    ring
  have hc := exponent_bound_aux p.t p.γ (b:ℝ) (Real.log (d.val:ℝ)) s hs
  exact nested_root_aux w u s (32 * p.t * (b:ℝ) / p.γ)
    (8 * p.t * (b:ℝ) / p.γ + 7 * (b:ℝ) * (Real.log (d.val:ℝ)) ^ 4 / (8 * p.γ)) hw hu'
    (by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith))
    hc

end Parisi.PinCoefficients.Proofs
