module
public import Parisi.Replicas.Statements.Observables

namespace Parisi.Replicas.Proofs

private lemma gramExpandAux {V : Type} [Fintype V] (w : V → ℝ) (σ : ℕ → Spin V) (n : ℕ)
    (a : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, a i * a j * weighted w σ i.val j.val) =
      ∑ x : V, w x * ∑ i : Fin n, ∑ j : Fin n, a i * a j * u σ i.val j.val x := by
  calc (∑ i : Fin n, ∑ j : Fin n, a i * a j * weighted w σ i.val j.val)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ x : V, a i * a j * (w x * u σ i.val j.val x) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold weighted
        rw [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ x : V, ∑ j : Fin n, a i * a j * (w x * u σ i.val j.val x) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ x : V, ∑ i : Fin n, ∑ j : Fin n, a i * a j * (w x * u σ i.val j.val x) :=
        Finset.sum_comm
    _ = ∑ x : V, w x * ∑ i : Fin n, ∑ j : Fin n, a i * a j * u σ i.val j.val x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

public theorem RepGramExpand : Parisi.RepGramExpandStatement := by
  intro V _ w σ n a
  exact gramExpandAux w σ n a

end Parisi.Replicas.Proofs
