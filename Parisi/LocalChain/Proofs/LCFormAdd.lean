module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcAdd_valid_aux {d : Dim} {L : Side} (F G : Form d L) (n R : ℕ)
    (hF : F.Valid n R) (hG : G.Valid n R) : (lcAdd F G).Valid n R := by
  intro a ha
  unfold lcAdd at ha ⊢
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hF a h
    exact ⟨h1, h2, le_trans h3 (le_max_left _ _), h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hG a h
    exact ⟨h1, h2, le_trans h3 (le_max_right _ _), h4⟩

private theorem lcAdd_mass_aux {d : Dim} {L : Side} (F G : Form d L) :
    (lcAdd F G).mass = F.mass + G.mass := by
  simp only [lcAdd, Form.mass, List.map_append, List.sum_append]

private theorem lcAdd_value_aux {d : Dim} {L : Side} (F G : Form d L) (σ : Config d L)
    (x : Torus d L) :
    (lcAdd F G).value σ x = F.value σ x + G.value σ x := by
  simp only [lcAdd, Form.value, List.map_append, List.sum_append]

public theorem LCFormAdd : Parisi.LCFormAddStatement := by
  unfold LCFormAddStatement
  intro d L F G
  refine ⟨?_, lcAdd_mass_aux F G, ?_⟩
  · intro n R hF hG
    exact lcAdd_valid_aux F G n R hF hG
  · intro σ x
    exact lcAdd_value_aux F G σ x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormAdd : Parisi.LCFormAddStatement :=
  Parisi.LocalChain.Proofs.LCFormAdd
