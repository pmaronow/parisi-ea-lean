module
public import Parisi.PinnedPairing.Statements.Summation

namespace Parisi.PinnedPairing.Proofs

private theorem pp_interp_core (B p P X a t δ : ℝ)
    (hp1 : 1 ≤ p) (hP : 1 ≤ P) (hX : 0 < X) (ha : 0 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hXB : X ^ (1 - δ) ≤ B * X) (ht1 : |t| ≤ p * P * X) (ht2 : |t| ≤ 2 * a) :
    |t| ≤ 2 * B * p * X * (P * a ^ δ) := by
  have hp0 : 0 ≤ p := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hX0 : 0 ≤ X := hX.le
  have hsub0 : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hsub1 : 1 - δ ≤ 1 := by linarith
  have hBX : 0 ≤ B * X := le_trans (Real.rpow_nonneg hX0 _) hXB
  have hsplit : |t| = |t| ^ (1 - δ) * |t| ^ δ := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg t) hsub0 hδ0, sub_add_cancel, Real.rpow_one]
  have h1 : |t| ^ (1 - δ) ≤ (p * P * X) ^ (1 - δ) :=
    Real.rpow_le_rpow (abs_nonneg t) ht1 hsub0
  have h2 : |t| ^ δ ≤ 2 * a ^ δ := by
    calc |t| ^ δ ≤ (2 * a) ^ δ := Real.rpow_le_rpow (abs_nonneg t) ht2 hδ0
      _ = 2 ^ δ * a ^ δ := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 * a ^ δ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ha δ)
        calc (2:ℝ) ^ δ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
          _ = 2 := Real.rpow_one 2
  have hU : (p * P * X) ^ (1 - δ) ≤ p * P * (B * X) := by
    rw [Real.mul_rpow (mul_nonneg hp0 hP0) hX0, Real.mul_rpow hp0 hP0]
    have hpd : p ^ (1 - δ) ≤ p := Real.rpow_le_self_of_one_le hp1 hsub1
    have hPd : P ^ (1 - δ) ≤ P := Real.rpow_le_self_of_one_le hP hsub1
    exact mul_le_mul (mul_le_mul hpd hPd (Real.rpow_nonneg hP0 _) hp0) hXB
      (Real.rpow_nonneg hX0 _) (mul_nonneg hp0 hP0)
  calc |t| = |t| ^ (1 - δ) * |t| ^ δ := hsplit
    _ ≤ (p * P * (B * X)) * (2 * a ^ δ) :=
      mul_le_mul (le_trans h1 hU) h2 (Real.rpow_nonneg (abs_nonneg t) _)
        (mul_nonneg (mul_nonneg hp0 hP0) hBX)
    _ = 2 * B * p * X * (P * a ^ δ) := by ring

public theorem ppInterpolate : Parisi.ppInterpolateStatement := by
  unfold Parisi.ppInterpolateStatement
  intro d m E X P a t hE hX hP ha hδ0 hδ1 hXB ht1 ht2
  have hp1 : 1 ≤ Real.exp (E * (m:ℝ) ^ 5) :=
    Real.one_le_exp (mul_nonneg hE (by positivity))
  have key := pp_interp_core (Parisi.Spatial.budget d 1 m) (Real.exp (E * (m:ℝ) ^ 5)) P X a t
    (Parisi.ppDelta m) hp1 hP hX ha hδ0 hδ1 hXB ht1 ht2
  unfold Parisi.ppLoss
  exact key

end Parisi.PinnedPairing.Proofs
