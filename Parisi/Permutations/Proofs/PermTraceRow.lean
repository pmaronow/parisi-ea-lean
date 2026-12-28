module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

private lemma permTrace_mixed {V : Type} [Fintype V] (K Q : Parisi.Profile V) (x : V) :
    ∑ y, K x y * Parisi.permCross K Q x y =
      ∑ y, ∑ j, K x y * K x j * Q y j := by
  refine Finset.sum_congr rfl (fun y _ => ?_)
  unfold Parisi.permCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma permTrace_first {V : Type} [Fintype V] (K Q : Parisi.Profile V) (x : V) :
    ∑ y, K x y * Parisi.permCross K Q x x =
      Parisi.Local.row K x * Parisi.permCross K Q x x := by
  unfold Parisi.Local.row
  rw [Finset.sum_mul]

public theorem PermTraceRow : Parisi.PermTraceRowStatement := by
  intro V hV K Q x
  unfold Parisi.permRemainder
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, permTrace_first K Q x,
    permTrace_mixed K Q x]

end Parisi.Permutations.Proofs
