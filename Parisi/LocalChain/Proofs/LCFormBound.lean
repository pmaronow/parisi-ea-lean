module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

private theorem atoms_sum_abs_le {d : Parisi.Dim} {L : Parisi.Side}
    (l : List (Parisi.Spatial.Atom d L)) (τ : Parisi.Spatial.Config d L)
    (hl : ∀ a ∈ l, Parisi.Spatial.UnitTest a.test) :
    |(l.map fun a => a.scalar * a.test τ).sum| ≤ (l.map fun a => |a.scalar|).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : |a.scalar * a.test τ| ≤ |a.scalar| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hl a (by simp) τ)
    have ht := ih (fun b hb => hl b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (abs_add_le _ _) (add_le_add ha ht)

public theorem LCFormBound : Parisi.LCFormBoundStatement := by
  intro d L F n R hF σ x
  exact atoms_sum_abs_le F.atoms (Parisi.Spatial.move σ x) (fun a ha => (hF a ha).1)

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormBound : Parisi.LCFormBoundStatement :=
  Parisi.LocalChain.Proofs.LCFormBound
