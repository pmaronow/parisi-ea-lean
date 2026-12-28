module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem wRow_nonneg' {d : Dim} (j : ℕ) : 0 ≤ wRow d j := by
  unfold wRow
  split_ifs
  · norm_num
  · exact Real.rpow_nonneg (by positivity) _

private theorem w_nonneg' {d : Dim} (hE : oeEta d) (j : ℕ) : 0 ≤ w d j := by
  unfold w
  split_ifs
  · norm_num
  · exact hE.1

private theorem hMoment_nonneg' (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) :
    0 ≤ hMoment p d L i m := by
  unfold hMoment
  exact add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)

private theorem weightedError_nonneg' {d : Dim} {L : Side} (p : Parameters) (i : System)
    (F : Field d L) (j m : ℕ) (hE : oeEta d) (hO : 0 ≤ osc p i F) :
    0 ≤ weightedError p i F j m := by
  unfold weightedError
  have h1 : 0 ≤ wRow d j * osc p i F := mul_nonneg (wRow_nonneg' j) hO
  have h2 : 0 ≤ w d j * (Real.sqrt (g p d L i) + hMoment p d L i m) * rms p i F := by
    apply mul_nonneg
    · apply mul_nonneg (w_nonneg' hE j)
      exact add_nonneg (Real.sqrt_nonneg _) (hMoment_nonneg' p d L i m)
    · unfold rms
      exact Real.sqrt_nonneg _
  exact add_nonneg h1 h2

private theorem wordCost_nonneg' (C : ℝ) (n m : ℕ) (hC : 0 < C) : 0 ≤ wordCost C n m := by
  unfold wordCost
  apply pow_nonneg
  exact mul_nonneg hC.le (Nat.cast_nonneg _)

public theorem oeFreeTotal : Parisi.oeFreeTotalStatement := by
  unfold Parisi.oeFreeTotalStatement
  intro d L p i F C j m n v R hC hE hO q hq0 hqv
  unfold oeFreeRate
  have hX : 0 ≤ wordCost C n m * (1 + 3 * (R:ℝ))^m * weightedError p i F j m := by
    apply mul_nonneg
    · apply mul_nonneg (wordCost_nonneg' C n m hC)
      positivity
    · exact weightedError_nonneg' p i F j m hE hO
  have hv : (0:ℝ) ≤ (v:ℝ) := Nat.cast_nonneg v
  calc q * ((v:ℝ) * wordCost C n m * (1 + 3 * (R:ℝ))^m * weightedError p i F j m)
      = q * ((v:ℝ) * (wordCost C n m * (1 + 3 * (R:ℝ))^m * weightedError p i F j m)) := by ring
    _ ≤ (v:ℝ) * ((v:ℝ) * (wordCost C n m * (1 + 3 * (R:ℝ))^m * weightedError p i F j m)) :=
        mul_le_mul_of_nonneg_right hqv (mul_nonneg hv hX)
    _ = (v:ℝ)^2 * wordCost C n m * (1 + 3 * (R:ℝ))^m * weightedError p i F j m := by ring

end Parisi.OddExpansion.Proofs
