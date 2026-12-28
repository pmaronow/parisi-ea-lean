module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

open Parisi.Local

private lemma faTranspose_lhs {V : Type} [Fintype V] (n : ℕ) (K : Profile V) (A : ℝ)
    (v : FaSigns n V) (g : Pairs n × V → ℝ) :
    lin (faHeight K A v) g =
      ∑ m : Pairs n, ∑ i : V, ∑ j : V, A * (K i j * sign (v (m, j)) * g (m, i)) := by
  unfold lin faHeight faBlock
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  try dsimp only
  ring

private lemma faTranspose_rhs {V : Type} [Fintype V] (n : ℕ) (K : Profile V) (A : ℝ)
    (v : FaSigns n V) (g : Pairs n × V → ℝ) :
    A * ∑ r : Pairs n × V, sign (v r) * ∑ j, K r.2 j * g (r.1, j) =
      ∑ m : Pairs n, ∑ i : V, ∑ j : V, A * (sign (v (m, i)) * K i j * g (m, j)) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  try dsimp only
  ring

private lemma faTranspose_pair {V : Type} [Fintype V] (n : ℕ) (K : Profile V)
    (hsym : ∀ x y, K x y = K y x) (A : ℝ) (v : FaSigns n V) (g : Pairs n × V → ℝ) :
    ∑ m : Pairs n, ∑ i : V, ∑ j : V, A * (K i j * sign (v (m, j)) * g (m, i)) =
      ∑ m : Pairs n, ∑ i : V, ∑ j : V, A * (sign (v (m, i)) * K i j * g (m, j)) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym b a]
  ring

public theorem faTranspose : Parisi.faTransposeStatement := by
  unfold Parisi.faTransposeStatement
  intro V _ n K A v g hK
  rw [faTranspose_lhs, faTranspose_rhs]
  exact faTranspose_pair n K hK.1 A v g

end Parisi.Factor.Proofs
