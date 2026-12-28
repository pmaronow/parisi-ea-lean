module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem mem_shiftPins_add (x h k : Torus d L) (B : Finset (Torus d L)) :
    x + (h + k) ∈ shiftPins x B ↔ h + k ∈ B := by
  unfold shiftPins
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzeq⟩
    have hz' : z = h + k := add_left_cancel hzeq
    exact hz' ▸ hz
  · intro hk
    exact ⟨h + k, hk, rfl⟩

public theorem TayCReindex : Parisi.TayCReindexStatement := by
  intro d L B N F P b s σ x
  dsimp only [Parisi.tayBad, Parisi.tayCOffsets]
  rw [Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => ?_)
  simp only [Equiv.coe_addLeft, add_assoc, mem_shiftPins_add, Parisi.tayCPart,
    Parisi.tayCInteraction, Parisi.Spatial.interaction, Parisi.Spatial.oneSwap]
  rfl

end Parisi.TaylorExpansion.Proofs
