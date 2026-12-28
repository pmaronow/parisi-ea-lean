module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcHighWalk_telescope {d : Dim} {L : Side} (z : ℕ → Torus d L) (n : ℕ) :
    ∑ j ∈ Finset.range n, lcHighEdge (z j) (z (j+1)) = lcHighEdge (z 0) (z n) :=
  Finset.sum_range_sub' (fun j : ℕ => fun σ : Config d L => act (torusK d L) (u σ 0 1) (z j)) n

public theorem LCHighWalk : Parisi.LCHighWalkStatement := by
  unfold Parisi.LCHighWalkStatement
  intro hG d L s
  have hD : GraphDistance (torusDist (d := d) (L := L)) := ((hG d).2.2 L).1
  obtain ⟨_, _, _, hsteps⟩ := hD
  obtain ⟨z, hz0, hzn, hstep⟩ := hsteps 0 s
  refine ⟨z, fun j hj => hstep j hj, ?_⟩
  rw [lcHighWalk_telescope z (radius s), hz0]
  exact congrArg (lcHighEdge 0) hzn.symm

end Parisi.LocalChain.Proofs
