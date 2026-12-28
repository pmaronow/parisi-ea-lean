module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open Parisi.Cascade

private lemma drift_eq_gap_sum (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r) :
    Parisi.FiniteRecursion.drift (levels ν q) (Parisi.FiniteRecursion.gaps p q) =
      p.t / 2 * ∑ i : Fin r, levels ν q i * ((q i.succ).val - (q i.castSucc).val) := by
  simp only [Parisi.FiniteRecursion.drift, Parisi.FiniteRecursion.gaps, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

public theorem Drift : Parisi.FiniteRecursion.DriftStatement := by
  unfold Parisi.FiniteRecursion.DriftStatement
  intro hG hF p ν r q hA
  have hM := hF hG ν r q hA
  rw [drift_eq_gap_sum p ν r q, hM]
  unfold Parisi.FiniteRecursion.lastVar
  ring

end Parisi.FiniteRecursion.Proofs
