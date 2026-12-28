module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Filter

private theorem exponent_real_bound (t γ L D b : ℝ) (ht : 0 < t) (hγ : 0 < γ)
    (hb0 : 0 ≤ b) (hL : L ≤ D) (hD : 32 ≤ D) (hbs : b ≤ Real.sqrt D)
    (hK : (16 * (8 * t / γ + 7 / (8 * γ))) ^ 2 ≤ D) :
    L + D - D ^ 5 / 4 + (8 * t * b / γ + 7 * b * D ^ 4 / (8 * γ)) ≤ -D ^ 5 / 8 := by
  have hD0 : 0 ≤ D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hK0 : 0 ≤ 8 * t / γ + 7 / (8 * γ) :=
    add_nonneg (div_nonneg (by linarith) hγ.le) (div_nonneg (by norm_num) (by linarith))
  have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hss : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0
  have h16 : 16 * (8 * t / γ + 7 / (8 * γ)) ≤ Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hK
    rwa [Real.sqrt_sq (show (0:ℝ) ≤ 16 * (8 * t / γ + 7 / (8 * γ)) by linarith)] at h
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD1
  have hD4 : 32 ≤ D ^ 4 := by
    have e : D ^ 4 = D * D ^ 3 := by ring
    rw [e]
    nlinarith

  have hcost : 8 * t * b / γ + 7 * b * D ^ 4 / (8 * γ)
      ≤ (8 * t / γ + 7 / (8 * γ)) * b * D ^ 4 := by
    have hbD : b ≤ b * D ^ 4 := le_mul_of_one_le_right hb0 (by linarith)
    have hA : 8 * t * b / γ ≤ (8 * t / γ) * (b * D ^ 4) := by
      have e : 8 * t * b / γ = (8 * t / γ) * b := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hbD (div_nonneg (by linarith) hγ.le)
    have hB : 7 * b * D ^ 4 / (8 * γ) = (7 / (8 * γ)) * (b * D ^ 4) := by ring
    have hE : (8 * t / γ + 7 / (8 * γ)) * b * D ^ 4
        = (8 * t / γ) * (b * D ^ 4) + (7 / (8 * γ)) * (b * D ^ 4) := by ring
    rw [hE, hB]
    linarith

  have hbK : (8 * t / γ + 7 / (8 * γ)) * b * D ^ 4
      ≤ (8 * t / γ + 7 / (8 * γ)) * Real.sqrt D * D ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbs hK0) (by positivity)

  have hsD : 16 * (8 * t / γ + 7 / (8 * γ)) * Real.sqrt D ≤ D := by
    have h := mul_le_mul_of_nonneg_right h16 hs0
    rw [hss] at h
    exact h
  have hbig : 16 * (8 * t / γ + 7 / (8 * γ)) * Real.sqrt D * D ^ 4 ≤ D ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hsD (show (0:ℝ) ≤ D ^ 4 by positivity)
    have e : D ^ 5 = D * D ^ 4 := by ring
    rw [e]
    exact h

  have h32 : 32 * D ≤ D ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hD4 hD0
    have e : D ^ 5 = D * D ^ 4 := by ring
    rw [e]
    linarith
  linarith [hcost, hbK, hbig, h32, hL]

public theorem PCGridExponent : Parisi.PCGridExponentStatement := by
  intro p C R _ _
  have hlog : Tendsto (fun d : Parisi.Dim => Real.log (d.val : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop
    (max 32 (max (Real.log (3 * C + R))
      ((16 * (8 * p.t / p.γ + 7 / (8 * p.γ))) ^ 2)))] with d hd
  have hd' : max 32 (max (Real.log (3 * C + R))
      ((16 * (8 * p.t / p.γ + 7 / (8 * p.γ))) ^ 2)) ≤ Real.log (d.val : ℝ) := hd
  have h1 : (32:ℝ) ≤ Real.log (d.val : ℝ) := le_trans (le_max_left _ _) hd'
  have h2 : Real.log (3 * C + R) ≤ Real.log (d.val : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd'
  have h3 : (16 * (8 * p.t / p.γ + 7 / (8 * p.γ))) ^ 2 ≤ Real.log (d.val : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd'
  intro b hb
  have hb' : (b : ℝ) ≤ Real.sqrt (Real.log (d.val : ℝ)) := hb
  have key := exponent_real_bound p.t p.γ (Real.log (3 * C + R)) (Real.log (d.val : ℝ))
    (b : ℝ) p.ht p.hγ (Nat.cast_nonneg b) h2 h1 hb' h3
  unfold Parisi.PC.gridMajorant Parisi.PC.gridCost
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [key]

end Parisi.PinCoefficients.Proofs
