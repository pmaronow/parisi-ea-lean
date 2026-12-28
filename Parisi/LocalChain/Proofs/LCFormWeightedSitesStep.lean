module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem mem_lcWeighted_atoms {d : Dim} {L : Side} (W : ℕ) (c : Vec d L)
    (G : Torus d L → Form d L) (a : Atom d L) (ha : a ∈ (lcWeighted W c G).atoms) :
    ∃ t, c t ≠ 0 ∧ a ∈ (lcScale (c t) (G t)).atoms := by
  have ha' : a ∈ Finset.univ.toList.flatMap fun t =>
      if c t = 0 then [] else (lcScale (c t) (G t)).atoms := ha
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp ha'
  by_cases hc : c t = 0
  · simp [hc] at ht
  · simp only [hc, ↓reduceIte] at ht
    exact ⟨t, hc, ht⟩

private theorem lcWeighted_valid_of_scale (hScale : LCFormScaleStatement) {d : Dim} {L : Side}
    (W n R : ℕ) (c : Vec d L) (G : Torus d L → Form d L)
    (h : ∀ t, c t ≠ 0 → (G t).Valid n R ∧ (G t).width ≤ W) :
    (lcWeighted W c G).Valid n R := by
  intro a ha
  obtain ⟨t, hc, hat⟩ := mem_lcWeighted_atoms W c G a ha
  obtain ⟨hV, hw⟩ := h t hc
  have hs : (lcScale (c t) (G t)).Valid n R := (hScale (c t) (G t)).1 n R hV
  obtain ⟨hU, hA, hcard, hr⟩ := hs a hat
  have hw' : (lcScale (c t) (G t)).width ≤ W := hw
  exact ⟨hU, hA, le_trans hcard hw', hr⟩

public theorem LCFormWeightedSitesStep : Parisi.LCFormWeightedSitesStepStatement := by
  intro hScale
  unfold Parisi.LCFormWeightedSitesStatement
  intro d L W n R c G h
  exact lcWeighted_valid_of_scale hScale W n R c G h

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormWeightedSitesStep : Parisi.LCFormWeightedSitesStepStatement :=
  Parisi.LocalChain.Proofs.LCFormWeightedSitesStep
