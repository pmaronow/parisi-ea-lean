module
public import Parisi.MixedPairs.Statements.Range
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Parisi.MixedPairs.Proofs

open Filter Topology

private lemma logCube_div_sqrt_tendsto :
    Tendsto (fun x : ℝ => Real.log x ^ ((3 : ℕ) : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop (((3 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero

private lemma eta_pointwise (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((-1 : ℝ) / 2) * Real.log x ^ (3 : ℕ) =
      Real.log x ^ ((3 : ℕ) : ℝ) / x ^ (1 / 2 : ℝ) := by
  have h1 : (-1 : ℝ) / 2 = -(1 / 2) := by ring
  rw [h1, Real.rpow_neg hx, Real.rpow_natCast]
  ring

private lemma natCast_val_tendsto :
    Tendsto (fun d : Parisi.Dim => ((d.val : ℕ) : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop

public theorem MixedPairsEta : Parisi.MixedPairsEtaStatement := by
  unfold Parisi.MixedPairsEtaStatement
  have hc := logCube_div_sqrt_tendsto.comp natCast_val_tendsto
  refine Tendsto.congr (fun d => ?_) hc
  have hx : (0 : ℝ) ≤ ((d.val : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold Parisi.Spatial.eta
  exact (eta_pointwise _ hx).symm

end Parisi.MixedPairs.Proofs
