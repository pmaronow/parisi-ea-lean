module
public import Parisi.GrowingComparison.Statements.Iteration

namespace Parisi.GrowingComparison.Proofs

private theorem extended_pins_le {d : Parisi.Dim} {A m b b' n v R : ℕ}
    (h : Parisi.Spatial.extended d A m b n v R) (hb : b' ≤ A * m ^ 8) :
    Parisi.Spatial.extended d A m b' n v R := by
  obtain ⟨⟨h1, h4, h5, h6, h7, _⟩, h8, h9, h10⟩ := h
  exact ⟨⟨h1, h4, h5, h6, h7, hb⟩, h8, h9, h10⟩

public theorem gcRegime : Parisi.gcRegimeStatement := by
  intro p a c A d L B W hsched hgc j hj
  obtain ⟨_, _, hbud, _, hlast⟩ := hsched
  obtain ⟨_, _, _, _, _, _, _, hcard⟩ := hgc.footprint
  have hcard' : B.card ≤
      Parisi.Spatial.starBudget (A * Parisi.Spatial.order a d ^ 4)
        (A * Parisi.Spatial.order a d ^ 4) := hcard
  have hpins : B.card ≤ 8 * A ^ 2 * Parisi.Spatial.order a d ^ 8 :=
    le_trans hcard' hbud
  exact extended_pins_le (hlast j hj).2 hpins

end Parisi.GrowingComparison.Proofs
