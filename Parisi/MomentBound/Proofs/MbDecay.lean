module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

private lemma mbFloor_eq_exp (d : Parisi.Dim) (m : ℕ) :
    Parisi.mbFloor d m = Real.exp (-((m:ℝ) * Real.log (d.val:ℝ))) := by
  have hd : (0:ℝ) < (d.val:ℝ) := by exact_mod_cast d.pos
  unfold Parisi.mbFloor
  change (d.val:ℝ) ^ (-(m:ℝ)) = _
  rw [Real.rpow_def_of_pos hd]
  congr 1
  ring

private lemma two_mul_le_sq (D : ℝ) (m : ℕ) (hD : 0 ≤ D) (hm : 2 * (m:ℝ) ≤ D) :
    2 * (m:ℝ) * D ≤ D ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hm hD
  nlinarith

private lemma small_le (D : ℝ) (m : ℕ) (hD : 16 ≤ D) (hm : 2 * (m:ℝ) ≤ D) :
    Real.exp (-D ^ 2 / 2) ≤ Real.exp (-((m:ℝ) * D)) := by
  apply Real.exp_le_exp.mpr
  have h := two_mul_le_sq D m (by linarith) hm
  nlinarith

private lemma poly_le (D : ℝ) (m : ℕ) (hD : 16 ≤ D) (hm : 2 * (m:ℝ) ≤ D) :
    2 * (m:ℝ) * D + Real.log 4 ≤ D ^ 5 / 2 := by
  have h := two_mul_le_sq D m (by linarith) hm
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hD2 : 256 ≤ D ^ 2 := by nlinarith
  have hD5 : D ^ 5 = (D ^ 2) ^ 2 * D := by ring
  have hA : (D ^ 2) ^ 2 * 16 ≤ (D ^ 2) ^ 2 * D :=
    mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  have hB : 256 * D ^ 2 ≤ (D ^ 2) ^ 2 := by nlinarith
  nlinarith

private lemma sqrt_le_exp (D : ℝ) (m : ℕ) (hD : 16 ≤ D) (hm : 2 * (m:ℝ) ≤ D) :
    Real.sqrt (4 * Real.exp (-D ^ 5 / 2)) ≤ Real.exp (-((m:ℝ) * D)) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have hsq : Real.exp (-((m:ℝ) * D)) ^ 2 = Real.exp (-(2 * (m:ℝ) * D)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : (4:ℝ) * Real.exp (-D ^ 5 / 2) = Real.exp (Real.log 4 + -D ^ 5 / 2) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hsq, h4]
  apply Real.exp_le_exp.mpr
  have := poly_le D m hD hm
  linarith

public theorem MbDecay : Parisi.MbDecayStatement := by
  intro d m h16 hm
  rw [mbFloor_eq_exp]
  constructor
  · exact sqrt_le_exp _ m h16 hm
  · unfold Parisi.Spatial.smallError
    exact small_le _ m h16 hm

end Parisi.MomentBound.Proofs
