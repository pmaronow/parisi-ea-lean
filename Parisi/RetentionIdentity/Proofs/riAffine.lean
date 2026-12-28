module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

private theorem summand_affine {V : Type} [Fintype V] [DecidableEq V] (a A B : ℝ)
    (g : Finset V → ℝ) (s : Finset V) :
    (if s.Nonempty then
        Parisi.Local.bernoulliMass a s * s.card / (a * Fintype.card V) * (A + B * g s) else 0)
      = A * (if s.Nonempty then
          Parisi.Local.bernoulliMass a s * s.card / (a * Fintype.card V) * 1 else 0)
        + B * (if s.Nonempty then
          Parisi.Local.bernoulliMass a s * s.card / (a * Fintype.card V) * g s else 0) := by
  split_ifs <;> ring

public theorem riAffine : Parisi.riAffineStatement := by
  unfold Parisi.riAffineStatement
  intro V _ _ _ a h1 g A B
  have h1' : ∑ s : Finset V, (if s.Nonempty then
      Parisi.Local.bernoulliMass a s * s.card / (a * Fintype.card V) * 1 else 0) = 1 := h1
  unfold Parisi.Local.distinguished
  rw [Finset.sum_congr rfl (fun s _ => summand_affine a A B g s), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1']
  ring

end Parisi.RetentionIdentity.Proofs
