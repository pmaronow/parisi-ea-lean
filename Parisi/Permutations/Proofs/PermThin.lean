module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

open Parisi Parisi.Local

private lemma permRemainder_le_rowSq_of_nonneg {V : Type} [Fintype V] (K Q : Profile V)
    (hQ : ∀ i j, 0 ≤ Q i j) (x : V) :
    permRemainder K Q x ≤ rowSq K x := by
  unfold permRemainder rowSq
  apply Finset.sum_le_sum
  intro y _
  have h1 : 1 - Q x y ≤ 1 := by linarith [hQ x y]
  have h2 : K x y ^ 2 * (1 - Q x y) ≤ K x y ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (K x y))
  exact h2.trans_eq (mul_one _)

public theorem PermThin : Parisi.PermThinStatement := by
  unfold Parisi.PermThinStatement
  intro V _ _ K Q hQ
  unfold Parisi.Local.thin Parisi.mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ => permRemainder_le_rowSq_of_nonneg K Q hQ x

end Parisi.Permutations.Proofs
