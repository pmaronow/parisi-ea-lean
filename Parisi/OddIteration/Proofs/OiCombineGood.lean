module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

public theorem OiCombineGood : Parisi.oiCombineGoodStatement := by
  unfold Parisi.oiCombineGoodStatement
  intro d L F r m n v R s E G hE hG
  unfold Parisi.oiGood at hE hG ⊢
  obtain ⟨hEc, hEs, hEv, hEw⟩ := hE
  obtain ⟨hGc, hGs, hGv, hGw⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Parisi.oiCombine]
  · intro a ha
    simp only [Parisi.oiCombine, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩ | hb
    · exact hEs b hb
    · exact hGs a hb
  · unfold Parisi.Spatial.Form.Valid
    intro c hc
    simp only [Parisi.oiCombine, List.mem_append, List.mem_map] at hc
    unfold Parisi.Spatial.Form.Valid at hEv hGv
    rcases hc with ⟨b, hb, rfl⟩ | hb
    · obtain ⟨h1, h2, h3, h4⟩ := hEv b hb
      exact ⟨h1, h2, Nat.le_trans h3 (le_max_left _ _), h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hGv c hb
      exact ⟨h1, h2, Nat.le_trans h3 (le_max_right _ _), h4⟩
  · simp only [Parisi.oiCombine]
    exact max_le hEw hGw

end Parisi.OddIteration.Proofs
