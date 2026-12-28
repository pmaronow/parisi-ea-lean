module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

private theorem emission_ok_widen {d : Parisi.Dim} {L : Parisi.Side}
    (e : Parisi.Spatial.Emission d L) (r : Parisi.Torus d L)
    (m n v w R : ℕ) (hvw : v ≤ w) (h : e.OK r m n v R) : e.OK r m n w R := by
  unfold Parisi.Spatial.Emission.OK at h ⊢
  exact ⟨h.1, le_trans h.2.1 hvw, h.2.2.1, h.2.2.2⟩

private theorem blend_children_source {d : Parisi.Dim} {L : Parisi.Side}
    {S T : Parisi.Spatial.Expansion d L} {z : ℝ × Parisi.Spatial.Node d L}
    (hR : Parisi.oeRules (1/2) (1/2) S T)
    (hz : z ∈ (Parisi.oeBlend (1/2) (1/2) S T).children) :
    (∃ u ∈ S.children, z.2 = u.2) ∨ (∃ u ∈ T.children, z.2 = u.2) :=
  hR.1.1 z hz

private theorem blend_signals_source {d : Parisi.Dim} {L : Parisi.Side}
    {S T : Parisi.Spatial.Expansion d L} {z : ℝ × Parisi.Spatial.Emission d L}
    (hR : Parisi.oeRules (1/2) (1/2) S T)
    (hz : z ∈ (Parisi.oeBlend (1/2) (1/2) S T).signals) :
    (∃ u ∈ S.signals, z.2 = u.2) ∨ (∃ u ∈ T.signals, z.2 = u.2) :=
  hR.2.1.1 z hz

public theorem oeHalfPinShape : Parisi.oeHalfPinShapeStatement := by
  unfold Parisi.oeHalfPinShapeStatement
  intro d L S T N M r c m n v R hW hlen hst hS hT hSch hR E
  have hS0 : S.signals = [] := hS.1
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases blend_children_source hR hz with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
    · rw [h]
      exact hSch u hu
    · obtain ⟨-, hTlen, -, hTstart⟩ := hT.2.2.1 u hu
      rw [h]
      exact ⟨by rw [hTlen]; omega, hTstart hlen hst⟩
  · intro z hz
    rcases blend_signals_source hR hz with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
    · rw [hS0] at hu
      simp at hu
    · obtain ⟨hOK, hTlen, hbR, hsR⟩ := hT.2.2.2 u hu
      rw [h]
      refine ⟨emission_ok_widen _ _ _ _ _ _ _ (Nat.add_le_add_right hW (6*m)) hOK,
        ?_, ?_, ?_⟩
      · rw [hTlen]
        exact hlen
      · omega
      · omega

end Parisi.OddExpansion.Proofs
