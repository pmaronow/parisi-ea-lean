module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma mbLoss_nonneg (d : Parisi.Dim) (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    0 ≤ Parisi.mbLoss d m M := by
  unfold Parisi.mbLoss
  have h1 : 0 ≤ Real.rpow M (1 - 1 / (m:ℝ)) := Real.rpow_nonneg hM _
  have h2 : 0 ≤ (1 / (d.val:ℝ)) ^ (2 * m - 2) := pow_nonneg (by positivity) _
  linarith

private lemma eta_nonneg (d : Parisi.Dim) : 0 ≤ Parisi.Spatial.eta d := by
  unfold Parisi.Spatial.eta
  have hd : 1 ≤ d.val := d.pos
  have h1 : (1:ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd
  have h2 : 0 ≤ Real.log (d.val : ℝ) := Real.log_nonneg h1
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg h2 3)

private lemma mbFloor_nonneg (d : Parisi.Dim) (m : ℕ) : 0 ≤ Parisi.mbFloor d m :=
  Real.rpow_nonneg (by positivity) _

private lemma mbTerms_nonneg (d : Parisi.Dim) (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    0 ≤ Parisi.mbTerms d m M := by
  unfold Parisi.mbTerms
  have h1 : 0 ≤ (1 / (d.val:ℝ)) * Parisi.mbLoss d m M :=
    mul_nonneg (by positivity) (mbLoss_nonneg d m M hM)
  have hs : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hf : 0 ≤ Parisi.mbFloor d m := mbFloor_nonneg d m
  have h2 : 0 ≤ Parisi.Spatial.eta d * (2 * Parisi.mbFloor d m + Real.sqrt M) * Real.sqrt M :=
    mul_nonneg (mul_nonneg (eta_nonneg d) (by linarith)) hs
  linarith

private lemma Xi_nonneg (m : ℕ) : 0 ≤ Parisi.Spatial.Xi m 2 1 1 := by
  unfold Parisi.Spatial.Xi
  positivity

public theorem MbCollect : Parisi.MbCollectStatement := by
  intro C d m M a b E hm hM hMab ha hE hX hb
  have hXi : 0 ≤ Real.rpow (Parisi.Spatial.Xi m 2 1 1) C :=
    Real.rpow_nonneg (Xi_nonneg m) C
  have hT : 0 ≤ Parisi.mbTerms d m M := mbTerms_nonneg d m M hM
  have hF : 0 ≤ Parisi.mbFloor d m := mbFloor_nonneg d m

  have hMab' : M ≤ 2 * |a| + |b| := by
    have h2a : 2 * a ≤ 2 * |a| := by linarith [le_abs_self a]
    have hb' : b ≤ |b| := le_abs_self b
    linarith

  have hE' : Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * E ≤
      Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * (128^m * Parisi.mbTerms d m M) :=
    mul_le_mul_of_nonneg_left hE hXi
  have hA : 2 * |a| ≤ 2 * Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * 128^m * Parisi.mbTerms d m M := by
    have h2 : 2 * |a| ≤ 2 * (Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * (128^m * Parisi.mbTerms d m M)) := by
      linarith [ha, hE']
    calc 2 * |a|
        ≤ 2 * (Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * (128^m * Parisi.mbTerms d m M)) := h2
      _ = 2 * Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * 128^m * Parisi.mbTerms d m M := by ring

  have hT2 : 2 * Real.rpow (Parisi.Spatial.Xi m 2 1 1) C * 128^m * Parisi.mbTerms d m M ≤
      Parisi.mbA (6*C+130) m * Parisi.mbTerms d m M :=
    mul_le_mul_of_nonneg_right hX hT
  unfold Parisi.mbSelf
  linarith [hMab', hA, hT2, hb]

end Parisi.MomentBound.Proofs
