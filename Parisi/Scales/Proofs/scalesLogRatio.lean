module
public import Parisi.Scales.Statements.Growth

namespace Parisi.Scales.Proofs

open Parisi

private lemma logScale_split (L : ℝ) (hL : 0 < L) :
    Real.rpow L (21 / 20 : ℝ) = Real.rpow L (1 / 20 : ℝ) * L := by
  have h1 : (21 / 20 : ℝ) = 1 / 20 + 1 := by norm_num
  have h2 : Real.rpow L (1 / 20 + 1) = Real.rpow L (1 / 20) * Real.rpow L 1 :=
    Real.rpow_add hL _ _
  have h3 : Real.rpow L 1 = L := Real.rpow_one L
  rw [h1, h2, h3]

private lemma logScale_eq (d : Dim) (hL : 0 < Real.log (d.val : ℝ)) :
    Parisi.logScale d = Real.log (d.val : ℝ) * Real.rpow (Real.log (d.val : ℝ)) (1 / 20 : ℝ) := by
  unfold Parisi.logScale
  rw [logScale_split _ hL, mul_comm]

private lemma log_scale_eq (d : Dim) (a : ℝ) :
    Real.log (Parisi.scale d a) = a * Parisi.logScale d := by
  unfold Parisi.scale
  exact Real.log_exp _

public theorem scalesLogRatio : Parisi.scalesLogRatioStatement := by
  unfold Parisi.scalesLogRatioStatement
  intro d a C hL
  have hd : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  have hpow : 0 < Real.rpow (d.val : ℝ) C := Real.rpow_pos_of_pos hd C
  have hsc : 0 < Parisi.scale d a := by
    unfold Parisi.scale
    exact Real.exp_pos _
  have hlogpow : Real.log (Real.rpow (d.val : ℝ) C) = C * Real.log (d.val : ℝ) :=
    Real.log_rpow hd C
  rw [Real.log_div hpow.ne' hsc.ne', hlogpow, log_scale_eq, logScale_eq d hL]
  ring

end Parisi.Scales.Proofs
