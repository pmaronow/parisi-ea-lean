module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

public theorem OiWeakenForm : Parisi.oiWeakenFormStatement := by
  intro d L F n R n' R' hn hR h
  unfold Parisi.Spatial.Form.Valid at h ⊢
  intro a ha
  obtain ⟨hu, hs, hw, hr⟩ := h a ha
  refine ⟨hu, ?_, hw, ?_⟩
  · intro σ τ hst
    exact hs σ τ (fun i hi x hx => hst i (Nat.lt_of_lt_of_le hi hn) x hx)
  · intro x hx
    exact le_trans (hr x hx) hR

end Parisi.OddIteration.Proofs
