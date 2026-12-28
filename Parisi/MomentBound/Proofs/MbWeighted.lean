module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

private lemma rpow_half_mul_self (x : ℝ) (hx : 0 < x) :
    x ^ ((-1:ℝ)/2) * x ^ ((-1:ℝ)/2) = x⁻¹ := by
  rw [← Real.rpow_add hx, show (-1:ℝ)/2 + (-1:ℝ)/2 = -1 by norm_num, Real.rpow_neg_one]

private lemma weighted_core (A E LM F G S O R N2 N128 dv : ℝ)
    (hA : 0 ≤ A) (hAA : A * A = dv⁻¹) (hE : 0 ≤ E) (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hR : 0 ≤ R) (hGF : G ≤ F) (hO : O ≤ N128 * A * LM) (hRS : R ≤ N2 * S)
    (hN : N2 ≤ N128) :
    A * O + E * (G + (F + S)) * R ≤ N128 * (dv⁻¹ * LM + E * (2 * F + S) * S) := by
  have h1 : A * O ≤ N128 * (dv⁻¹ * LM) := by
    have e : A * (N128 * A * LM) = N128 * (dv⁻¹ * LM) := by
      rw [← hAA]; ring
    exact (mul_le_mul_of_nonneg_left hO hA).trans e.le
  have hK : 0 ≤ E * (2 * F + S) := mul_nonneg hE (by linarith)
  have hEG : E * (G + (F + S)) ≤ E * (2 * F + S) :=
    mul_le_mul_of_nonneg_left (by linarith) hE
  have h2 : E * (G + (F + S)) * R ≤ E * (2 * F + S) * R :=
    mul_le_mul_of_nonneg_right hEG hR
  have h3 : E * (2 * F + S) * R ≤ E * (2 * F + S) * (N2 * S) :=
    mul_le_mul_of_nonneg_left hRS hK
  have h4 : E * (2 * F + S) * (N2 * S) ≤ E * (2 * F + S) * (N128 * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN hS) hK
  have h5 : E * (2 * F + S) * (N128 * S) = N128 * (E * (2 * F + S) * S) := by ring
  have h7 : E * (G + (F + S)) * R ≤ N128 * (E * (2 * F + S) * S) :=
    h2.trans (h3.trans (h4.trans h5.le))
  have h6 : N128 * (dv⁻¹ * LM + E * (2 * F + S) * S)
      = N128 * (dv⁻¹ * LM) + N128 * (E * (2 * F + S) * S) := by ring
  rw [h6]
  exact add_le_add h1 h7

public theorem MbWeighted : Parisi.MbWeightedStatement := by
  unfold Parisi.MbWeightedStatement
  intro p d L m hOsc hRms hg
  have hdv1 : (1:ℝ) ≤ (d.val:ℝ) := Nat.one_le_cast.mpr d.pos
  have hdpos : (0:ℝ) < (d.val:ℝ) := by linarith
  have hL : 0 ≤ Real.log (d.val:ℝ) := Real.log_nonneg hdv1
  have hA : 0 ≤ Real.rpow (d.val:ℝ) ((-1:ℝ)/2) := Real.rpow_nonneg hdpos.le _
  have hAA := rpow_half_mul_self (d.val:ℝ) hdpos
  have hE : 0 ≤ Parisi.Spatial.eta d := by
    unfold Parisi.Spatial.eta
    exact mul_nonneg hA (pow_nonneg hL 3)
  have hF : 0 ≤ mbFloor d m := by
    unfold mbFloor
    exact Real.rpow_nonneg hdpos.le _
  have hS : 0 ≤ Real.sqrt (mbM p d L .auxiliary m) := Real.sqrt_nonneg _
  have hR : 0 ≤ rms p .auxiliary (mbPower d L m) := Real.sqrt_nonneg _
  have hN : (2:ℝ)^m ≤ (128:ℝ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hGF : Real.sqrt (g p d L .auxiliary) ≤ mbFloor d m := hg
  have hO : osc p .auxiliary (mbPower d L m)
      ≤ (128:ℝ)^m * Real.rpow (d.val:ℝ) ((-1:ℝ)/2) * mbLoss d m (mbM p d L .auxiliary m) :=
    hOsc
  have hRS : rms p .auxiliary (mbPower d L m)
      ≤ (2:ℝ)^m * Real.sqrt (mbM p d L .auxiliary m) := hRms
  have key := weighted_core (Real.rpow (d.val:ℝ) ((-1:ℝ)/2)) (Parisi.Spatial.eta d)
    (mbLoss d m (mbM p d L .auxiliary m)) (mbFloor d m) (Real.sqrt (g p d L .auxiliary))
    (Real.sqrt (mbM p d L .auxiliary m)) (osc p .auxiliary (mbPower d L m))
    (rms p .auxiliary (mbPower d L m)) ((2:ℝ)^m) ((128:ℝ)^m) (d.val:ℝ)
    hA hAA hE hF hS hR hGF hO hRS hN
  have hH : hMoment p d L .auxiliary m
      = mbFloor d m + Real.sqrt (mbM p d L .auxiliary m) := rfl
  have hwr : wRow d 1 = Real.rpow (d.val:ℝ) ((-1:ℝ)/2) := by
    simp [wRow]
  have hw : w d 1 = Parisi.Spatial.eta d := by
    simp [w]
  unfold weightedError mbTerms
  rw [hwr, hw, hH, one_div]
  exact key

end Parisi.MomentBound.Proofs
