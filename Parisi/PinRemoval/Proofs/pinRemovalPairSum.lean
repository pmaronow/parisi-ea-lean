module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private theorem testSum_pairs {X A : Type} [Fintype X] [Fintype A] {n : ℕ}
    (r : X × A → ℝ) (f : (Fin n → X) → ℝ) :
    testSum r (fun t : Fin n → X × A => f (fun i => (t i).1)) =
      ∑ s : Fin n → X, ∑ τ : Fin n → A, (∏ i, r (s i, τ i)) * f s := by
  have key : ∑ t : Fin n → X × A, joint r t * f (fun i => (t i).1) =
      ∑ p : (Fin n → X) × (Fin n → A), (∏ i, r (p.1 i, p.2 i)) * f p.1 := by
    let e : (Fin n → X × A) ≃ (Fin n → X) × (Fin n → A) :=
      Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => A)
    refine Fintype.sum_equiv e _ _ ?_
    intro t
    rfl
  dsimp only [testSum]
  exact key.trans (Fintype.sum_prod_type _)

private theorem prod_marginal {X A : Type} [Fintype X] [Fintype A] {n : ℕ}
    (r : X × A → ℝ) (s : Fin n → X) :
    (∏ i, marginal r (s i)) = ∑ τ : Fin n → A, ∏ i, r (s i, τ i) := by
  unfold marginal
  exact Fintype.prod_sum (fun i a => r (s i, a))

public theorem pinRemovalPairSum : Parisi.pinRemovalPairSumStatement := by
  intro X A _ _ r n f
  rw [testSum_pairs]
  unfold testSum joint
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [prod_marginal, Finset.sum_mul]

end Parisi.PinRemoval.Proofs
