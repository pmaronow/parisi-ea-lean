module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

private theorem form_valid_weaken {d : Dim} {L : Side} {F : Parisi.Spatial.Form d L}
    {n R n' R' : ℕ} (hn : n ≤ n') (hR : R ≤ R')
    (hF : F.Valid n R) : F.Valid n' R' := by
  unfold Parisi.Spatial.Form.Valid at hF ⊢
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := hF a ha
  refine ⟨h1, ?_, h3, fun x hx => le_trans (h4 x hx) hR⟩
  unfold Parisi.Spatial.AtSites at h2 ⊢
  intro σ τ hagree
  exact h2 σ τ (fun i hi => hagree i (Nat.lt_of_lt_of_le hi hn))

public theorem TayFormWeaken : Parisi.TayFormWeakenStatement := by
  intro d L n v R n' v' R' c c' f h hn hv hR hc
  unfold Parisi.tayRep at h
  obtain ⟨F, hF, hw, hm, hval⟩ := h
  exact ⟨F, form_valid_weaken hn hR hF, le_trans hw hv, le_trans hm hc, hval⟩

end Parisi.TaylorExpansion.Proofs
