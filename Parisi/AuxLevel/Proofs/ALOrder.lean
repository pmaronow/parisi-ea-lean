module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

private theorem alOrder_of (p : Parameters) (d : Dim) (L : Side) : alOrder p d L := by
  intro F G hF hG hle
  unfold pathMean
  apply integral_mono
  · exact integrable_finsetSum _ fun σ _ => hF σ
  · exact integrable_finsetSum _ fun σ _ => hG σ
  · intro z
    exact Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (hle z σ) (Real.exp_pos _).le

public theorem ALOrder : Parisi.ALOrderStatement := by
  intro p d L
  exact alOrder_of p d L

end Parisi.AuxLevel.Proofs
