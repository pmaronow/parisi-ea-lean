module
public import Parisi.OddExpansion.Statements.Errors

namespace Parisi.OddExpansion.Proofs

private theorem eta_le_w_aux (d : Parisi.Dim) (j : ℕ) (hη0 : 0 ≤ Parisi.Spatial.eta d)
    (hη1 : Parisi.Spatial.eta d ≤ 1/2) :
    Parisi.Spatial.eta d ≤ Parisi.Spatial.w d j ∧ 0 ≤ Parisi.Spatial.w d j := by
  unfold Parisi.Spatial.w
  split_ifs
  · exact ⟨by linarith, zero_le_one⟩
  · exact ⟨le_rfl, hη0⟩

private theorem wRow_nonneg_aux (d : Parisi.Dim) (j : ℕ) : 0 ≤ Parisi.Spatial.wRow d j := by
  unfold Parisi.Spatial.wRow
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

public theorem oeWeights : Parisi.oeWeightsStatement := by
  unfold Parisi.oeWeightsStatement
  intro d L p i j m hη hF
  unfold Parisi.oeEta at hη
  unfold Parisi.oeFloor at hF
  have hfl := hF p i
  have hw := eta_le_w_aux d j hη.1 hη.2
  have hM : 0 ≤ Parisi.Spatial.hMoment p d L i m := by
    unfold Parisi.Spatial.hMoment
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  refine ⟨wRow_nonneg_aux d j, hw.2, hM, ?_⟩
  exact le_trans hfl (mul_le_mul_of_nonneg_right hw.1 hM)

end Parisi.OddExpansion.Proofs
