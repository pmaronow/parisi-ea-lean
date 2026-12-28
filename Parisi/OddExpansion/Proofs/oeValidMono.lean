module
public import Parisi.OddExpansion.Statements.Blend

namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem oeAtSites_mono {d : Dim} {L : Side} {n k : ℕ}
    {Z : Finset (Torus d L)} {F : Test d L}
    (hnk : n ≤ k) (h : AtSites n Z F) : AtSites k Z F := by
  unfold AtSites at h ⊢
  intro σ τ hag
  exact h σ τ (fun i hi x hx => hag i (lt_of_lt_of_le hi hnk) x hx)

private theorem oeValid_mono {d : Dim} {L : Side} {G : Form d L} {n R k S : ℕ}
    (hnk : n ≤ k) (hRS : R ≤ S) (hG : G.Valid n R) : G.Valid k S := by
  unfold Form.Valid at hG ⊢
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := hG a ha
  exact ⟨h1, oeAtSites_mono hnk h2, h3, fun x hx => le_trans (h4 x hx) hRS⟩

public theorem oeValidMono : Parisi.oeValidMonoStatement := by
  unfold Parisi.oeValidMonoStatement
  intro d L G n R k S hnk hRS hG
  exact oeValid_mono hnk hRS hG

end Parisi.OddExpansion.Proofs
