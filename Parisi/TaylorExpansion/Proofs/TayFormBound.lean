module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem abs_atom_sum_le {d : Dim} {L : Side} (σ : Config d L) (x : Torus d L) :
    ∀ l : List (Atom d L), (∀ a ∈ l, UnitTest a.test) →
      |(l.map fun a => a.scalar * a.test (move σ x)).sum| ≤
        (l.map fun a => |a.scalar|).sum
  | [], _ => by simp
  | a :: l, h => by
    have hu : |a.test (move σ x)| ≤ 1 := h a (by simp) (move σ x)
    have hl := abs_atom_sum_le σ x l (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu) hl

public theorem TayFormBound : Parisi.TayFormBoundStatement := by
  intro d L n v R c f hrep σ x
  obtain ⟨F, hF, _, hmass, hval⟩ := hrep
  have hu : ∀ a ∈ F.atoms, UnitTest a.test := fun a ha => (hF a ha).1
  have key := abs_atom_sum_le σ x F.atoms hu
  rw [← hval]
  exact le_trans key hmass

end Parisi.TaylorExpansion.Proofs
