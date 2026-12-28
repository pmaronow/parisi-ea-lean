module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

private theorem tailCost_pos_root (C q : ℝ) (b n k : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    0 < Parisi.Spatial.tailCost C b n k q := by
  have hCq : 0 < C * q := mul_pos (by linarith) (by linarith)
  have hr : 0 < 1 + (k:ℝ) := by positivity
  unfold Parisi.Spatial.tailCost Parisi.Spatial.pinCost
  change 0 < (C * q) ^ q * Real.exp (C * b * ((n:ℝ) + q + 1) ^ 2) * (1 + (k:ℝ)) ^ (-q)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hCq q) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hr _)

private theorem log_tailCost_root (C q : ℝ) (b n k : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    Real.log (Parisi.Spatial.tailCost C b n k q) =
      q * Real.log (C * q) + C * b * ((n:ℝ) + q + 1) ^ 2 + (-q) * Real.log (1 + (k:ℝ)) := by
  have hCq : 0 < C * q := mul_pos (by linarith) (by linarith)
  have hr : 0 < 1 + (k:ℝ) := by positivity
  have h1 : 0 < (C * q) ^ q := Real.rpow_pos_of_pos hCq q
  have h2 : 0 < Real.exp (C * b * ((n:ℝ) + q + 1) ^ 2) := Real.exp_pos _
  have h3 : 0 < (1 + (k:ℝ)) ^ (-q) := Real.rpow_pos_of_pos hr _
  unfold Parisi.Spatial.tailCost Parisi.Spatial.pinCost
  change Real.log ((C * q) ^ q * Real.exp (C * b * ((n:ℝ) + q + 1) ^ 2) * (1 + (k:ℝ)) ^ (-q)) = _
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_rpow hCq, Real.log_exp, Real.log_rpow hr]

public theorem PsGRoot : Parisi.PsGRootStatement := by
  intro C q M b n k e hC hq hM hqe
  dsimp only
  have hT : 0 < Parisi.Spatial.tailCost C b n k q := tailCost_pos_root C q b n k hC hq
  have hr : 0 < 1 + (k:ℝ) := by positivity
  have hmin : 0 < min 1 (Parisi.Spatial.tailCost C b n k q) := lt_min one_pos hT
  have hMinv : 0 ≤ 1 / M := (one_div_pos.mpr hM).le
  refine ⟨Real.rpow_nonneg hmin.le _, ?_⟩
  refine (Real.rpow_le_rpow hmin.le (min_le_right _ _) hMinv).trans ?_
  have e1 : (Parisi.Spatial.tailCost C b n k q) ^ (1 / M)
      = Real.exp (Real.log (Parisi.Spatial.tailCost C b n k q) * (1 / M)) :=
    Real.rpow_def_of_pos hT _
  have hpow : (1 + (k:ℝ)) ^ e = Real.exp ((e:ℝ) * Real.log (1 + (k:ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  rw [e1, hpow, ← Real.exp_sub, log_tailCost_root C q b n k hC hq, ← hqe]
  apply le_of_eq
  congr 1
  ring
