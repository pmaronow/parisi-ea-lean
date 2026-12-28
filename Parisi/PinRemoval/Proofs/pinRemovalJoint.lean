module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private theorem joint_nonneg {U : Type} [Fintype U] (p : U → ℝ) (hp : ∀ u, 0 ≤ p u)
    (n : ℕ) (t : Fin n → U) : 0 ≤ joint p t := by
  unfold joint
  exact Finset.prod_nonneg (fun a _ => hp (t a))

private theorem sum_joint {U : Type} [Fintype U] (p : U → ℝ) (n : ℕ) :
    ∑ t : Fin n → U, joint p t = ∏ _a : Fin n, ∑ u, p u := by
  unfold joint
  exact (Fintype.prod_sum (fun (_ : Fin n) (u : U) => p u)).symm

public theorem pinRemovalJoint : Parisi.pinRemovalJointStatement := by
  intro U _ p hp n
  obtain ⟨hnn, hsum⟩ := hp
  unfold PM
  refine ⟨fun t => joint_nonneg p hnn n t, ?_⟩
  show ∑ t : Fin n → U, joint p t = 1
  rw [sum_joint p n, hsum, Finset.prod_const_one]

end Parisi.PinRemoval.Proofs
