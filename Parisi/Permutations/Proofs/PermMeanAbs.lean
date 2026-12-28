module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

open Finset

private lemma sum_abs_sq_le {V : Type} [Fintype V] (a : V → ℝ) :
    (∑ i, |a i|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ)) (fun i => |a i|)
  simpa [sq_abs, Finset.card_univ] using h

public theorem PermMeanAbs : Parisi.PermMeanAbsStatement := by
  intro V _ _ a
  simp only [Parisi.mean]
  apply Real.le_sqrt_of_sq_le
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS := sum_abs_sq_le a
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  calc (∑ i, |a i|) ^ 2 * (Fintype.card V : ℝ)
      ≤ ((Fintype.card V : ℝ) * ∑ i, a i ^ 2) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hS hN.le
    _ = (∑ i, a i ^ 2) * (Fintype.card V : ℝ) ^ 2 := by ring

end Parisi.Permutations.Proofs
