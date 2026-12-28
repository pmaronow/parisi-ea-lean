module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

private lemma dim_one_le (d : Parisi.Dim) : (1:ℝ) ≤ (d.val:ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

private lemma inv_dim_nonneg (d : Parisi.Dim) : (0:ℝ) ≤ 1/(d.val:ℝ) := by
  positivity

private lemma inv_dim_le_one (d : Parisi.Dim) : 1/(d.val:ℝ) ≤ 1 := by
  have h := dim_one_le d
  rw [div_le_one (by linarith)]
  exact h

private lemma floor_eq (d : Parisi.Dim) (m : ℕ) :
    (1/(d.val:ℝ))^m = Parisi.mbFloor d m := by
  have hnn : (0:ℝ) ≤ (d.val:ℝ) := by positivity
  unfold Parisi.mbFloor
  show (1/(d.val:ℝ))^m = (d.val:ℝ) ^ (-(m:ℝ))
  rw [Real.rpow_neg hnn, Real.rpow_natCast, one_div, inv_pow]

private lemma floor_pos (d : Parisi.Dim) (m : ℕ) : 0 < Parisi.mbFloor d m := by
  have hpos : (0:ℝ) < (d.val:ℝ) := by linarith [dim_one_le d]
  unfold Parisi.mbFloor
  exact Real.rpow_pos_of_pos hpos _

private lemma floor_le_one (d : Parisi.Dim) (m : ℕ) : Parisi.mbFloor d m ≤ 1 := by
  unfold Parisi.mbFloor
  apply Real.rpow_le_one_of_one_le_of_nonpos (dim_one_le d)
  have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  linarith

private lemma eta_nonneg (d : Parisi.Dim) : 0 ≤ Parisi.Spatial.eta d := by
  unfold Parisi.Spatial.eta
  have hlog : 0 ≤ Real.log (d.val:ℝ) := Real.log_nonneg (dim_one_le d)
  apply mul_nonneg
  · exact Real.rpow_nonneg (by positivity) _
  · exact pow_nonneg hlog 3

public theorem MbPowers : Parisi.MbPowersStatement := by
  unfold Parisi.MbPowersStatement
  intro d m hm
  have hx0 := inv_dim_nonneg d
  have hx1 := inv_dim_le_one d
  have hf := floor_eq d m
  refine ⟨hf, ?_, floor_pos d m, floor_le_one d m, eta_nonneg d⟩
  rw [← hf, ← pow_succ']
  apply pow_le_pow_of_le_one hx0 hx1
  omega

end Parisi.MomentBound.Proofs
