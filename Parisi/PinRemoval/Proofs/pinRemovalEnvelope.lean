module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem abs_fill_le_envelope (n : ℕ) (F : DisorderTest d L) (z : Noise (Torus d L))
    (t : Fin n → Spin (Torus d L)) :
    |F z (fill n t)| ≤ envelope n F z :=
  Finset.le_sup' (fun s : Fin n → Spin (Torus d L) => |F z (fill n s)|) (Finset.mem_univ t)

public theorem pinRemovalEnvelope : Parisi.pinRemovalEnvelopeStatement := by
  intro d L n F z
  refine ⟨?_, ?_⟩
  · exact le_trans (abs_nonneg _)
      (abs_fill_le_envelope n F z (fun _ => fun _ => true))
  · intro t
    exact abs_fill_le_envelope n F z t

end Parisi.PinRemoval.Proofs
