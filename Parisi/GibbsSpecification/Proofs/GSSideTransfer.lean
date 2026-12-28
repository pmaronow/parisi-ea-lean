module
public import Parisi.GibbsSpecification.Statements.Finite

namespace Parisi.GibbsSpecification.Proofs

public theorem GSSideTransfer : Parisi.GSSideTransferStatement := by
  unfold Parisi.GSSideTransferStatement
  intro hg hr hrep hcut
  unfold Parisi.GSSideZeroStatement
  intro p d A W f hf hbd
  filter_upwards [(hg d).2.1 (SpinGlass.latticeCutoffSites A 1 ∪ W)] with L hL
  obtain ⟨n, hn, rfl⟩ : ∃ (n : ℕ) (hn : 0 < n), gsSide n hn = L :=
    ⟨L.val - 2, by have := L.property; omega,
      Subtype.ext (by have := L.property; show L.val - 2 + 2 = L.val; omega)⟩
  intro ω
  exact hcut hr hrep p d A W f hf hbd n hn hL ω

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSSideTransfer : Parisi.GSSideTransferStatement :=
  Parisi.GibbsSpecification.Proofs.GSSideTransfer

end Parisi
