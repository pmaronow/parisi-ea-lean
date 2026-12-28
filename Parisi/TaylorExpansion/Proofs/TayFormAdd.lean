module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

private theorem valid_append_of_width {d : Dim} {L : Side} {n R v : ℕ}
    {F G : Form d L} (hF : F.Valid n R) (hG : G.Valid n R)
    (hFw : F.width ≤ v) (hGw : G.width ≤ v) :
    Form.Valid (⟨v, F.atoms ++ G.atoms⟩ : Form d L) n R := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hF a h
    exact ⟨h1, h2, le_trans h3 hFw, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hG a h
    exact ⟨h1, h2, le_trans h3 hGw, h4⟩

public theorem TayFormAdd : Parisi.TayFormAddStatement := by
  unfold Parisi.TayFormAddStatement
  intro d L n v R c e f g hf hg
  unfold Parisi.tayRep at hf hg ⊢
  obtain ⟨F, hFv, hFw, hFm, hFf⟩ := hf
  obtain ⟨G, hGv, hGw, hGm, hGf⟩ := hg
  refine ⟨⟨v, F.atoms ++ G.atoms⟩, valid_append_of_width hFv hGv hFw hGw, le_rfl, ?_, ?_⟩
  · simp only [Form.mass, List.map_append, List.sum_append]
    exact add_le_add hFm hGm
  · funext σ x
    have h1 : F.value σ x = f σ x := congrFun (congrFun hFf σ) x
    have h2 : G.value σ x = g σ x := congrFun (congrFun hGf σ) x
    rw [← h1, ← h2]
    simp only [Form.value, List.map_append, List.sum_append]

end Parisi.TaylorExpansion.Proofs
