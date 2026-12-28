module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

public theorem LCAdvanceSites : Parisi.LCAdvanceSitesStatement := by
  intro hW hR hN d L s b W n R G hG
  refine hW W n (R+1) (convolve s true 0) (fun t => lcShift t (G (b-t))) ?_
  intro t hct
  have hv := (hR (G (b-t)) n R (hG (b-t)).1 t t).1
  have hr : radius t ≤ 1 := ((hN s).2 t).2 hct
  refine ⟨?_, le_of_eq (hG (b-t)).2⟩
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := hv a ha
  exact ⟨h1, h2, h3, fun x hx => le_trans (h4 x hx) (by omega)⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCAdvanceSites : Parisi.LCAdvanceSitesStatement :=
  Parisi.LocalChain.Proofs.LCAdvanceSites
