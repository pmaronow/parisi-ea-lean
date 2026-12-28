module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

private theorem crAtSites_mono {d : Dim} {L : Side} {n n' : ℕ}
    {Z : Finset (Torus d L)} {F : Test d L}
    (hn : n ≤ n') (hF : AtSites n Z F) : AtSites n' Z F := by
  intro σ τ hst
  exact hF σ τ (fun i hi => hst i (Nat.lt_of_lt_of_le hi hn))

private theorem crValid_mono {d : Dim} {L : Side} {G : Form d L} {n n' R R' : ℕ}
    (hG : G.Valid n R) (hn : n ≤ n') (hR : R ≤ R') : G.Valid n' R' := by
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := hG a ha
  exact ⟨h1, crAtSites_mono hn h2, h3, fun x hx => Nat.le_trans (h4 x hx) hR⟩

public theorem CRRepPad : Parisi.CRRepPadStatement := by
  intro d L F n v R n' v' R' a a' h hn hv hR ha
  obtain ⟨G, hG, hw, hm, hval⟩ := h
  exact ⟨G, crValid_mono hG hn hR, Nat.le_trans hw hv, le_trans hm ha, hval⟩

end Parisi.ComparisonRecursion.Proofs
