module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial

private lemma pathAt_depth_apply {d : Dim} {L : Side} (z : Path d L) (x : Torus d L) :
    pathAt z (depth d) x = Real.sqrt (delta d) * ∑ i, z i x := by
  unfold pathAt
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp

private lemma twist_pathAt_depth {d : Dim} {L : Side} (s : ℝ) (z : Path d L)
    (σ : Spin (Torus d L)) :
    twist (fun _ => s) (pathAt z (depth d)) σ =
      ∑ i : Fin (depth d), twist (fun _ => s * Real.sqrt (delta d)) (z i) σ := by
  simp only [twist, pathAt_depth_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

private lemma twist_zero_right {d : Dim} {L : Side} (a : Vec d L) (σ : Spin (Torus d L)) :
    twist a 0 σ = 0 := by
  simp [twist]

public theorem auxPathIPEnergy : Parisi.auxPathIPEnergyStatement := by
  unfold Parisi.auxPathIPEnergyStatement
  intro d L H s p σ v
  have hL : OAI.IsingPerceptron.cascadeCoordinateEnergy (depth d) (Parisi.AuxPath.IP.fixed H 0)
      (Parisi.AuxPath.IP.energyMap d L s p) (σ, v) =
      Parisi.AuxPath.IP.fixed H 0 σ + ∑ i : Fin (depth d),
        twist (fun _ => s * Real.sqrt (delta d)) (p.2 (OAI.IsingPerceptron.edgeAt (depth d) v i)) σ :=
    rfl
  have hR : Parisi.AuxPath.IP.fixed
      (Parisi.AuxPath.IP.fieldEnergy H s (Parisi.AuxPath.IP.coordZ p v)) 0 σ =
      Parisi.AuxPath.IP.fixed H 0 σ + ∑ i : Fin (depth d),
        twist (fun _ => s * Real.sqrt (delta d)) (p.2 (OAI.IsingPerceptron.edgeAt (depth d) v i)) σ := by
    unfold Parisi.AuxPath.IP.fixed Parisi.AuxPath.IP.fieldEnergy
    rw [twist_pathAt_depth, twist_zero_right]
    simp only [Parisi.AuxPath.IP.coordZ, add_zero]
    ring
  rw [hL, hR]

end Parisi.AuxPath.Proofs
