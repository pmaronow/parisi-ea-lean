module
public import Parisi.TorusProfile.Statements.Bonds

namespace Parisi.TorusProfile.Proofs

open Parisi

private theorem torusDist_comm_tp {d : Dim} {L : Side} (x y : Torus d L) :
    torusDist x y = torusDist y x := by
  unfold torusDist
  exact Finset.sum_congr rfl fun j _ => min_comm _ _

private theorem axis_mem_neighbors_tp {d : Dim} {L : Side} (x : Torus d L) (i : Axis d) :
    x + axis i ∈ (neighbors x).val :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem bond_dist_tp {d : Dim} {L : Side} (hN : TPNeighbors d L)
    (x : Torus d L) (i : Axis d) :
    torusDist x (x + axis i) = 1 ∧ torusDist (x + axis i) x = 1 := by
  have h1 : torusDist x (x + axis i) = 1 := (hN x (x + axis i)).1 (axis_mem_neighbors_tp x i)
  exact ⟨h1, by rw [torusDist_comm_tp]; exact h1⟩

private theorem torusK_adj_tp {d : Dim} {L : Side} {x y : Torus d L}
    (h : torusDist x y = 1) :
    torusK d L x y = (2 * (d.val : ℝ))⁻¹ := by
  unfold torusK
  simp [h]

public theorem tpStepEntry : Parisi.tpStepEntryStatement := by
  unfold Parisi.tpStepEntryStatement
  intro d L b _hK hN hO q
  obtain ⟨h1, h2⟩ := bond_dist_tp hN q.1 q.2
  have hK1 : torusK d L q.1 (q.1 + axis q.2) = (2 * (d.val : ℝ))⁻¹ := torusK_adj_tp h1
  have hK2 : torusK d L (q.1 + axis q.2) q.1 = (2 * (d.val : ℝ))⁻¹ := torusK_adj_tp h2
  unfold edgeEntry
  rw [hO q, Sym2.lift_mk]
  dsimp only
  rw [hK1, hK2]
  ring

end Parisi.TorusProfile.Proofs
