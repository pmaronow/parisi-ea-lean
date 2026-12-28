module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

private theorem ppReverse_len {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.len J.reverse = Parisi.Spatial.len J := by
  unfold Parisi.Spatial.len
  rw [List.map_reverse, List.sum_reverse]

private theorem ppReverse_chainWidth {d : Parisi.Dim} {L : Parisi.Side}
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.chainWidth J.reverse = Parisi.Spatial.chainWidth J := by
  unfold Parisi.Spatial.chainWidth
  rw [List.map_reverse, List.sum_reverse]

private theorem ppReverse_atSites {d : Parisi.Dim} {L : Parisi.Side}
    {n k : ℕ} {Z : Finset (Parisi.Torus d L)} {F : Parisi.Spatial.Test d L}
    (h : Parisi.Spatial.AtSites n Z F) : Parisi.Spatial.AtSites (n+k) Z F := by
  unfold Parisi.Spatial.AtSites at h ⊢
  intro σ τ hag
  exact h σ τ (fun i hi x hx => hag i (lt_of_lt_of_le hi (Nat.le_add_right n k)) x hx)

private theorem ppReverse_small {d : Parisi.Dim} {L : Parisi.Side}
    {F : Parisi.Spatial.Form d L} {n R k : ℕ}
    (h : F.Small n R) : F.Small (n+k) (4*R+3) := by
  unfold Parisi.Spatial.Form.Small Parisi.Spatial.Form.Valid at h ⊢
  obtain ⟨hV, hm⟩ := h
  refine ⟨fun a ha => ?_, hm⟩
  obtain ⟨h1, h2, h3, h4⟩ := hV a ha
  exact ⟨h1, ppReverse_atSites h2, h3, fun x hx => le_trans (h4 x hx) (by omega)⟩

private theorem ppReverse_chainOK {d : Parisi.Dim} {L : Parisi.Side}
    {J : Parisi.Spatial.Chain d L} {r : Parisi.Torus d L} {n R k : ℕ}
    (h : Parisi.Spatial.chainOK J r n R) :
    Parisi.Spatial.chainOK J.reverse r (n+k) (4*R+3) := by
  unfold Parisi.Spatial.chainOK at h ⊢
  intro C hC
  obtain ⟨hS, hE⟩ := h C (List.mem_reverse.mp hC)
  exact ⟨ppReverse_small hS, hE⟩

public theorem ppReverse : Parisi.ppReverseStatement := by
  unfold Parisi.ppReverseStatement
  intro d L J r n k R h
  exact ⟨ppReverse_chainOK h, ppReverse_len J, ppReverse_chainWidth J⟩

end Parisi.PinnedPairing.Proofs
