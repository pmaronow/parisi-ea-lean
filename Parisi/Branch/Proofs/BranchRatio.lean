module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

private theorem partition_pos_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) : 0 < Parisi.partition H := by
  have : Nonempty (Parisi.Spin V) := ⟨fun _ => true⟩
  unfold Parisi.partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem lap_one_aux {V : Type} [Fintype V] [DecidableEq V]
    (H Y : Parisi.Spin V → ℝ) :
    Parisi.Branch.lap (Parisi.Branch.bw H) Y 1
      = Parisi.partition (fun σ => H σ + Y σ) / Parisi.partition H := by
  unfold Parisi.Branch.lap Parisi.Branch.avg Parisi.Branch.bw Parisi.partition
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [Real.exp_add, one_mul]
  ring

private theorem lap_neg_one_aux {V : Type} [Fintype V] [DecidableEq V]
    (H Y : Parisi.Spin V → ℝ) :
    Parisi.Branch.lap (Parisi.Branch.bw H) Y (-1)
      = Parisi.partition (fun σ => H σ + -Y σ) / Parisi.partition H := by
  unfold Parisi.Branch.lap Parisi.Branch.avg Parisi.Branch.bw Parisi.partition
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [Real.exp_add, neg_one_mul]
  ring

private theorem avg_tilt_aux {V : Type} [Fintype V] [DecidableEq V]
    (H Y : Parisi.Spin V → ℝ) :
    Parisi.Branch.avg (Parisi.Branch.bw (fun σ => H σ + Y σ))
        (fun σ => Real.exp (-2 * Y σ))
      = Parisi.partition (fun σ => H σ + -Y σ) / Parisi.partition (fun σ => H σ + Y σ) := by
  unfold Parisi.Branch.avg Parisi.Branch.bw Parisi.partition
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hexp : Real.exp (H σ + Y σ) * Real.exp (-2 * Y σ) = Real.exp (H σ + -Y σ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_mul_eq_mul_div, hexp]

public theorem BranchRatio : Parisi.BranchRatioStatement := by
  intro V _ _ H Y
  have hP : 0 < Parisi.partition H := partition_pos_aux H
  have hQ : 0 < Parisi.partition (fun σ => H σ + Y σ) := partition_pos_aux _
  rw [lap_one_aux, lap_neg_one_aux, avg_tilt_aux]
  refine ⟨div_pos hQ hP, ?_⟩
  rw [div_div_div_cancel_right₀ hP.ne']

end Parisi.Branch.Proofs
