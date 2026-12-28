module
public import Parisi.ScheduleBounds.Statements.Scalar

namespace Parisi.ScheduleBounds.Proofs

open Parisi

private lemma logScale_split {x : ℝ} (hx : 0 < x) :
    Real.rpow x (21/20 : ℝ) = x * Real.rpow x (1/20 : ℝ) := by
  show x ^ (21/20 : ℝ) = x * x ^ (1/20 : ℝ)
  have h : (21/20 : ℝ) = 1 + 1/20 := by norm_num
  rw [h, Real.rpow_add hx, Real.rpow_one]

private lemma rounds_ge (a : ℝ) (d : Dim) :
    (a+1) * Real.rpow (Real.log (d.val : ℝ)) (1/20 : ℝ) ≤ (Spatial.rounds a d : ℝ) := by
  unfold Spatial.rounds
  exact Nat.le_ceil _

private lemma scale_le_rpow_rounds (a : ℝ) (d : Dim) (hd : 2 ≤ d.val) :
    Parisi.scale d (a+1) ≤ Real.rpow (d.val : ℝ) (Spatial.rounds a d : ℝ) := by
  have h2 : (2 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd
  have h1 : (1 : ℝ) < (d.val : ℝ) := by linarith
  have ht : 0 < (d.val : ℝ) := by linarith
  have hx : 0 < Real.log (d.val : ℝ) := Real.log_pos h1
  have hr := rounds_ge a d
  unfold Parisi.scale Parisi.logScale
  rw [show Real.rpow (d.val : ℝ) (Spatial.rounds a d : ℝ)
      = Real.exp (Real.log (d.val : ℝ) * (Spatial.rounds a d : ℝ)) from Real.rpow_def_of_pos ht _]
  apply Real.exp_le_exp.mpr
  rw [logScale_split hx]
  have hmul := mul_le_mul_of_nonneg_left hr hx.le
  calc (a+1) * (Real.log (d.val : ℝ) * Real.rpow (Real.log (d.val : ℝ)) (1/20 : ℝ))
      = Real.log (d.val : ℝ) * ((a+1) * Real.rpow (Real.log (d.val : ℝ)) (1/20 : ℝ)) := by ring
    _ ≤ Real.log (d.val : ℝ) * (Spatial.rounds a d : ℝ) := hmul

public theorem sbCeilingScale : Parisi.sbCeilingScaleStatement := by
  intro a d _ha hd
  exact scale_le_rpow_rounds a d hd

end Parisi.ScheduleBounds.Proofs
