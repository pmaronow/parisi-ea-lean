module
public import Parisi.Concentration.Statements.Entropy

namespace Parisi.Concentration.Proofs

open Filter Topology
open Parisi.Local

private theorem sqNorm_smul_eq_mul {n : ℕ} (t : ℝ) (w : Fin n → ℝ) :
    sqNorm (t • w) = t ^ 2 * sqNorm w := by
  unfold sqNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem slope_sq_le {n : ℕ} (L : ℝ) (Z : (Fin n → ℝ) → ℝ) (hL : lip L Z)
    (x w : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    (t⁻¹ * (Z (x + t • w) - Z x)) ^ 2 ≤ L ^ 2 * sqNorm w := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : (Z (x + t • w) - Z x) ^ 2 ≤ L ^ 2 * sqNorm (x + t • w - x) := hL _ _
  have h2 : x + t • w - x = t • w := by abel
  rw [h2, sqNorm_smul_eq_mul] at h1
  have h3 : (t⁻¹ * (Z (x + t • w) - Z x)) ^ 2 = (t⁻¹) ^ 2 * (Z (x + t • w) - Z x) ^ 2 :=
    mul_pow _ _ _
  rw [h3]
  calc (t⁻¹) ^ 2 * (Z (x + t • w) - Z x) ^ 2
      ≤ (t⁻¹) ^ 2 * (L ^ 2 * (t ^ 2 * sqNorm w)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = L ^ 2 * sqNorm w * (t⁻¹ * t) ^ 2 := by ring
    _ = L ^ 2 * sqNorm w := by rw [inv_mul_cancel₀ ht0]; ring

public theorem ConcSlope : Parisi.ConcSlopeStatement := by
  unfold Parisi.ConcSlopeStatement
  intro n Z L hL hZ x w
  have hd : HasFDerivAt Z (fderiv ℝ Z x) x := (hZ x).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    simpa using h
  have hd' : HasFDerivAt Z (fderiv ℝ Z x) ((fun t : ℝ => x + t • w) 0) := by
    simpa using hd
  have hc : HasDerivAt (fun t : ℝ => Z (x + t • w)) (fderiv ℝ Z x w) 0 := by
    have h := hd'.comp_hasDerivAt (0 : ℝ) hγ
    exact h
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (Z (x + t • w) - Z x)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ Z x w)) := by
    simpa [smul_eq_mul] using hc.tendsto_slope_zero_right
  have hsq : Tendsto (fun t : ℝ => (t⁻¹ * (Z (x + t • w) - Z x)) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ Z x w ^ 2)) := hlim.pow 2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t⁻¹ * (Z (x + t • w) - Z x)) ^ 2 ≤ L ^ 2 * sqNorm w :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => slope_sq_le L Z hL x w t (Set.mem_Ioi.mp ht))
  exact le_of_tendsto hsq hev

end Parisi.Concentration.Proofs
