module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

private lemma one_le_dim_real (d : Parisi.Dim) : (1 : ℝ) ≤ ((d.val : ℕ) : ℝ) :=
  Nat.one_le_cast.mpr (Nat.succ_le_of_lt d.pos)

private lemma log_dim_nonneg (d : Parisi.Dim) : 0 ≤ Real.log ((d.val : ℕ) : ℝ) :=
  Real.log_nonneg (one_le_dim_real d)

private lemma kappa_pos' (d : Parisi.Dim) : 0 < Parisi.Spatial.kappa d :=
  Real.exp_pos _

private lemma kappa_le_one' (d : Parisi.Dim) : Parisi.Spatial.kappa d ≤ 1 := by
  unfold Parisi.Spatial.kappa
  rw [Real.exp_le_one_iff]
  have h : 0 ≤ Real.log ((d.val : ℕ) : ℝ) ^ 5 := pow_nonneg (log_dim_nonneg d) 5
  linarith

private lemma angle_eq' (d : Parisi.Dim) :
    Parisi.ST.angle d = Parisi.Spatial.kappa d ^ (1 / 4 : ℝ) := rfl

private lemma angle_pos' (d : Parisi.Dim) : 0 < Parisi.ST.angle d := by
  rw [angle_eq']
  exact Real.rpow_pos_of_pos (kappa_pos' d) _

private lemma angle_le_one' (d : Parisi.Dim) : Parisi.ST.angle d ≤ 1 := by
  rw [angle_eq']
  exact Real.rpow_le_one (kappa_pos' d).le (kappa_le_one' d) (by norm_num)

private lemma sqrt_kappa_eq_angle_sq (d : Parisi.Dim) :
    Real.sqrt (Parisi.Spatial.kappa d) = Parisi.ST.angle d * Parisi.ST.angle d := by
  rw [angle_eq', Real.sqrt_eq_rpow, ← Real.rpow_add (kappa_pos' d)]
  norm_num

public theorem StChoice : Parisi.StChoiceStatement := by
  intro d
  exact ⟨⟨angle_pos' d, angle_le_one' d⟩, sqrt_kappa_eq_angle_sq d⟩

end Parisi.SingleTransfer.Proofs
