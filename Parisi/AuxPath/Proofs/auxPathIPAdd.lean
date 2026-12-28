module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath.IP Parisi.Spatial

private theorem twist_add_scaled {d : Dim} {L : Side} (a b : Vec d L) (c : ℝ)
    (σ : Spin (Torus d L)) :
    twist (fun _ => 1) a σ + twist (fun _ => c) b σ
      = twist (fun _ => 1) (fun x => a x + c * b x) σ := by
  simp only [twist]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

public theorem auxPathIPAdd : Parisi.auxPathIPAddStatement := by
  intro d L H s x y
  funext σ
  simp only [Pi.add_apply, fixed, stepEnergy]
  linarith [twist_add_scaled x y (s * Real.sqrt (delta d)) σ]

end Parisi.AuxPath.Proofs
