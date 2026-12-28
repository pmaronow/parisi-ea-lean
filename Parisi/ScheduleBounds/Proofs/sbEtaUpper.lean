module
public import Parisi.ScheduleBounds.Statements.Scalar

namespace Parisi.ScheduleBounds.Proofs

private lemma sbEta_one_le (d : Parisi.Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

public theorem sbEtaUpper : Parisi.sbEtaUpperStatement := by
  intro d D m hD
  unfold Parisi.Spatial.budget Parisi.Spatial.eta
  have hx : (1:ℝ) ≤ (d.val : ℝ) := sbEta_one_le d
  have hx0 : (0:ℝ) < (d.val : ℝ) := by linarith
  have hl : 0 ≤ Real.log (d.val : ℝ) := Real.log_nonneg hx
  have hl3 : 0 ≤ (Real.log (d.val : ℝ)) ^ 3 := pow_nonneg hl 3
  have hB : 0 ≤ Real.rpow (d.val : ℝ) (D / m) := Real.rpow_nonneg hx0.le _
  have hE : 0 ≤ Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2) := Real.rpow_nonneg hx0.le _
  have hmul : Real.rpow (d.val : ℝ) (D / m) * Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2)
      = Real.rpow (d.val : ℝ) (D / m + (-1 : ℝ) / 2) :=
    (Real.rpow_add hx0 _ _).symm
  have hle : Real.rpow (d.val : ℝ) (D / m + (-1 : ℝ) / 2)
      ≤ Real.rpow (d.val : ℝ) (-(1/4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hneg : Real.rpow (d.val : ℝ) (-(1/4 : ℝ)) = (Real.rpow (d.val : ℝ) (1/4 : ℝ))⁻¹ :=
    Real.rpow_neg hx0.le _
  have key : Real.rpow (d.val : ℝ) (D / m) * Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2)
      ≤ (Real.rpow (d.val : ℝ) (1/4 : ℝ))⁻¹ := by
    rw [hmul, ← hneg]
    exact hle
  have hreassoc : Real.rpow (d.val : ℝ) (D / m)
      * (Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2) * Real.log (d.val : ℝ) ^ 3)
      = (Real.rpow (d.val : ℝ) (D / m) * Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2))
        * Real.log (d.val : ℝ) ^ 3 := by
    ring
  rw [hreassoc]
  constructor
  · exact mul_nonneg (mul_nonneg hB hE) hl3
  · calc (Real.rpow (d.val : ℝ) (D / m) * Real.rpow (d.val : ℝ) ((-1 : ℝ) / 2))
          * Real.log (d.val : ℝ) ^ 3
        ≤ (Real.rpow (d.val : ℝ) (1/4 : ℝ))⁻¹ * Real.log (d.val : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right key hl3
      _ = Real.log (d.val : ℝ) ^ 3 / Real.rpow (d.val : ℝ) (1/4 : ℝ) := by
          ring

end Parisi.ScheduleBounds.Proofs
