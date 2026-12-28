module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

theorem lcNormScaledRow_sizeSq_smul_le {d : Dim} {L : Side} (c : ℝ) (r : Torus d L → ℝ)
    (hc : |c| ≤ 1) :
    sizeSq (fun y => c * r y) ≤ sizeSq r := by
  have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc
  unfold sizeSq
  apply Finset.sum_le_sum
  intro y _
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hc2

public theorem LCNormScaledRow : Parisi.LCNormScaledRowStatement := by
  intro d L v A M a hv hM hA
  unfold RowBound at hA ⊢
  obtain ⟨ha0, hAx⟩ := hA
  refine ⟨ha0, fun x => ?_⟩
  have hMx : M x = fun y => v x * A x y := funext fun y => hM x y
  rw [hMx]
  exact (lcNormScaledRow_sizeSq_smul_le (v x) (A x) (hv x)).trans (hAx x)

end Parisi.LocalChain.Proofs
