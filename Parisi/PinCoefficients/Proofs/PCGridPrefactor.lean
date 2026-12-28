module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Filter

private theorem pcg_kappa_rpow_quarter (d : Parisi.Dim) :
    Real.rpow (Parisi.Spatial.kappa d) (1/4:ℝ) =
      Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) := by
  show Parisi.Spatial.kappa d ^ (1/4:ℝ) = _
  unfold Parisi.Spatial.kappa
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

private theorem pcg_kappa_le_quarter (d : Parisi.Dim) (hD : 0 ≤ Real.log ((d.val : ℕ) : ℝ)) :
    Parisi.Spatial.kappa d ≤ Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) := by
  unfold Parisi.Spatial.kappa
  apply Real.exp_le_exp.2
  have h5 : 0 ≤ (Real.log ((d.val : ℕ) : ℝ)) ^ 5 := pow_nonneg hD 5
  linarith

private theorem pcg_kappa_nonneg (d : Parisi.Dim) : 0 ≤ Parisi.Spatial.kappa d := by
  unfold Parisi.Spatial.kappa
  exact (Real.exp_pos _).le

private theorem pcg_one_le_sqrt {D : ℝ} (hD : 1 ≤ D) : 1 ≤ Real.sqrt D := by
  have h := Real.sqrt_le_sqrt hD
  rwa [Real.sqrt_one] at h

private theorem pcg_sqrt_le_self {D : ℝ} (hD : 1 ≤ D) : Real.sqrt D ≤ D := by
  have h1 := pcg_one_le_sqrt hD
  have h2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg D)]

private theorem pcg_sqrt_five_le (d b : ℝ) (hd : 0 ≤ d) (hbd : b ≤ d) :
    Real.sqrt (5 * d * b) ≤ 3 * d := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg hd (sub_nonneg.2 hbd), mul_nonneg hd hd]

private theorem pcg_majorant_eq (C R : ℝ) (d : ℝ) (h3CR : 0 < 3 * C + R) (hd : 0 < d) :
    Real.exp (Real.log (3 * C + R) + Real.log d - (Real.log d) ^ 5 / 4) =
      (3 * C + R) * d * Real.exp (-(Real.log d) ^ 5 / 4) := by
  have e : Real.log (3 * C + R) + Real.log d - (Real.log d) ^ 5 / 4 =
      Real.log (3 * C + R) + Real.log d + (-(Real.log d) ^ 5 / 4) := by ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_log h3CR, Real.exp_log hd]

public theorem PCGridPrefactor : Parisi.PCGridPrefactorStatement := by
  unfold Parisi.PCGridPrefactorStatement
  intro C R hC hR
  have hlog : Tendsto (fun d : Parisi.Dim => Real.log ((d.val : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop 1] with d hd
  intro b hb
  have hdpos : (0:ℝ) < ((d.val : ℕ) : ℝ) := Nat.cast_pos.mpr d.pos
  have hDd : Real.log ((d.val : ℕ) : ℝ) ≤ ((d.val : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos hdpos
    linarith
  have hbD : (b : ℝ) ≤ Real.log ((d.val : ℕ) : ℝ) := hb.trans (pcg_sqrt_le_self hd)
  have hbd : (b : ℝ) ≤ ((d.val : ℕ) : ℝ) := hbD.trans hDd
  have hR0 : 0 ≤ R := hR.le
  have hD0 : 0 ≤ Real.log ((d.val : ℕ) : ℝ) := by linarith
  have h3CR : 0 < 3 * C + R := by linarith
  have hκ := pcg_kappa_rpow_quarter d
  have hκle := pcg_kappa_le_quarter d hD0
  have hκ0 := pcg_kappa_nonneg d
  have hE0 : 0 ≤ Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) := (Real.exp_pos _).le
  have hsq := pcg_sqrt_five_le ((d.val : ℕ) : ℝ) (b : ℝ) hdpos.le hbd
  have hMaj := pcg_majorant_eq C R ((d.val : ℕ) : ℝ) h3CR hdpos
  unfold Parisi.PC.gridRaw Parisi.PC.gridMajorant
  rw [hMaj, hκ]
  have h1 : C * Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) *
      Real.sqrt (5 * ((d.val : ℕ) : ℝ) * (b : ℝ)) ≤
      C * Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) * (3 * ((d.val : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hE0)
  have h2 : R * (b : ℝ) * Parisi.Spatial.kappa d ≤
      R * ((d.val : ℕ) : ℝ) * Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) := by
    calc R * (b : ℝ) * Parisi.Spatial.kappa d
        ≤ R * ((d.val : ℕ) : ℝ) * Parisi.Spatial.kappa d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hR0) hκ0
      _ ≤ R * ((d.val : ℕ) : ℝ) * Real.exp (-(Real.log ((d.val : ℕ) : ℝ)) ^ 5 / 4) :=
          mul_le_mul_of_nonneg_left hκle (mul_nonneg hR0 hdpos.le)
  linarith [h1, h2]

end Parisi.PinCoefficients.Proofs
