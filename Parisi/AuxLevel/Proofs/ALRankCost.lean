module
public import Parisi.AuxLevel.Statements.Scale

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma exp_product_identity (X Y : ℝ) :
    Real.exp (X - Y / 4) * Real.exp (-X) = Real.exp (-Y / 4) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma exp_square_identity (X Y : ℝ) :
    (4 * Real.exp (X - Y / 4)) ^ 2 * (Real.exp (-X) ^ 2 / 2) = 8 * Real.exp (-Y / 2) := by
  have hsq : Real.exp (-Y / 2) = Real.exp (-Y / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← exp_product_identity X Y]
  ring

private lemma sqrt_ratio_le (ρ δ X Y : ℝ)
    (hδ : Real.exp (-X) ^ 2 / 2 ≤ δ) (hρ : ρ ≤ 2 * Real.exp (-Y / 2)) :
    Real.sqrt (2 * ρ / δ) ≤ 4 * Real.exp (X - Y / 4) := by
  have hpos : 0 < Real.exp (-X) ^ 2 / 2 := by positivity
  have hδpos : 0 < δ := lt_of_lt_of_le hpos hδ
  have hw : 0 < Real.exp (-Y / 2) := Real.exp_pos _
  have hm : 0 ≤ 4 * Real.exp (X - Y / 4) := by positivity
  rw [Real.sqrt_le_left hm, div_le_iff₀ hδpos]
  have h1 : 2 * ρ ≤ 4 * Real.exp (-Y / 2) := by linarith
  have h2 : 4 * Real.exp (-Y / 2) ≤ 8 * Real.exp (-Y / 2) := by linarith
  have h3 : (4 * Real.exp (X - Y / 4)) ^ 2 * (Real.exp (-X) ^ 2 / 2) ≤
      (4 * Real.exp (X - Y / 4)) ^ 2 * δ :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  rw [exp_square_identity X Y] at h3
  linarith

private lemma alErr_core (lev ρ δ X Y : ℝ)
    (hlev : lev ≤ 2 * Real.exp X)
    (hδ : Real.exp (-X) ^ 2 / 2 ≤ δ) (hρ : ρ ≤ 2 * Real.exp (-Y / 2)) :
    lev * Real.sqrt (2 * ρ / δ) ≤ 8 * Real.exp (2 * X - Y / 4) := by
  have hs := sqrt_ratio_le ρ δ X Y hδ hρ
  calc lev * Real.sqrt (2 * ρ / δ)
      ≤ (2 * Real.exp X) * (4 * Real.exp (X - Y / 4)) :=
        mul_le_mul hlev hs (Real.sqrt_nonneg _) (by positivity)
    _ = 8 * Real.exp (2 * X - Y / 4) := by
        rw [show 2 * X - Y / 4 = X + (X - Y / 4) by ring, Real.exp_add]
        ring

public theorem ALRankCost : Parisi.ALRankCostStatement := by
  intro d L hlev hδ hρ
  unfold alErr
  have hκinv : (kappa d)⁻¹ = Real.exp (Real.log d.val ^ 5) := by
    unfold kappa
    rw [Real.exp_neg, inv_inv]
  have hlev' : (levels d : ℝ) ≤ 2 * Real.exp (Real.log d.val ^ 5) := by
    rw [← hκinv]
    exact hlev
  have hδ' : Real.exp (-(Real.log d.val ^ 5)) ^ 2 / 2 ≤ delta d := hδ
  exact alErr_core (levels d : ℝ) (rho d L) (delta d) (Real.log d.val ^ 5)
    (Real.log d.val ^ 6) hlev' hδ' hρ

end Parisi.AuxLevel.Proofs
