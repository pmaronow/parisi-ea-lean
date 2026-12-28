module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

private theorem oiSmall_mono {d : Parisi.Dim} {L : Parisi.Side}
    (hW : Parisi.oiWeakenFormStatement) (F : Parisi.Spatial.Form d L)
    (n R n' R' : ℕ) (hn : n ≤ n') (hR : R ≤ R')
    (h : F.Small n R) : F.Small n' R' := by
  unfold Parisi.Spatial.Form.Small at h ⊢
  exact ⟨hW d L F n R n' R' hn hR h.1, h.2⟩

private theorem oiEmission_mono {d : Parisi.Dim} {L : Parisi.Side}
    (hW : Parisi.oiWeakenFormStatement) (e : Parisi.Spatial.Emission d L)
    (r : Parisi.Torus d L) (m n v R n' v' R' : ℕ)
    (hn : n ≤ n') (hv : v ≤ v') (hR : R ≤ R') (h : e.OK r m n v R) :
    e.OK r m n' v' R' := by
  unfold Parisi.Spatial.Emission.OK Parisi.Spatial.chainOK Parisi.Spatial.Shift.OK at h ⊢
  obtain ⟨hc, hw, hl, hs0, hs1, hr1, hr2, hn1, hn2, hne⟩ := h
  refine ⟨fun C hC => ?_, le_trans hw hv, hl, hs0, hs1,
    le_trans hr1 hR, le_trans hr2 hR, lt_of_lt_of_le hn1 hn, lt_of_lt_of_le hn2 hn, hne⟩
  obtain ⟨hsm, hev⟩ := hc C hC
  exact ⟨oiSmall_mono hW C n R n' R' hn hR hsm, hev⟩

public theorem OiWeakenSignal : Parisi.oiWeakenSignalStatement := by
  unfold Parisi.oiWeakenSignalStatement
  intro hW d L e r m n v R n' v' R' hn hv hR h
  exact oiEmission_mono hW e r m n v R n' v' R' hn hv hR h

end Parisi.OddIteration.Proofs
