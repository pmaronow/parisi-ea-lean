module
public import Parisi.OddIteration.Statements.Stage

namespace Parisi.OddIteration.Proofs

public theorem OiEligible : Parisi.oiEligibleStatement := by
  intro d L x t N hReady ht hTrack hLen
  obtain ⟨-, hMom, hn, hv, hr, hAll⟩ := hReady
  obtain ⟨hRad, -, -, -, hSmall⟩ := hAll t ht
  obtain ⟨hOK, hEnds⟩ := hTrack
  have hRadius : Parisi.Spatial.radius x.r ≤ x.rad t := le_trans hr hRad
  have hN : 1 ≤ x.slots t := by
    show 1 ≤ x.n + 4 * x.m * t
    exact le_trans hn (Nat.le_add_right _ _)
  have hV : 1 ≤ x.sites t := by
    show 1 ≤ x.v + 6 * x.m * t
    exact le_trans hv (Nat.le_add_right _ _)
  unfold Parisi.Spatial.stepOK
  exact ⟨hMom, hN, hV, hRadius, hOK, hEnds, hLen, hSmall⟩

end Parisi.OddIteration.Proofs
