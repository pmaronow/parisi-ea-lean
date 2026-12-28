module
public import Parisi.RetentionIdentity.Statements.Statistics

namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem riLinear_expand (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (i : V)
    (x : V → ℝ) :
    (∑ s : Finset V, riMark a i s * riLinear a s x) =
      ∑ j : V, x j / a * ∑ s : Finset V, riMark a i s * riBit s j := by
  have h1 : ∀ s : Finset V, riMark a i s * riLinear a s x
      = ∑ j : V, x j / a * (riMark a i s * riBit s j) := by
    intro s
    unfold riLinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]

private theorem riLinear_mean_of_first (hfirst : Parisi.riMarkFirstStatement)
    (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (ha : 0 < a) (i : V) (x : V → ℝ)
    (hi : x i = 0) :
    (∑ s : Finset V, riMark a i s * riLinear a s x) = ∑ j : V, x j := by
  rw [riLinear_expand V a i x]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j = i
  · rw [hj, hi, zero_div, zero_mul]
  · have hfj : ∑ s : Finset V, riMark a i s * riBit s j = a :=
      hfirst V a ha i j hj
    rw [hfj]
    have ha' : a ≠ 0 := ne_of_gt ha
    field_simp

public theorem riLinearMeanStep : Parisi.riLinearMeanStepStatement := by
  intro hfirst
  unfold Parisi.riLinearMeanStatement
  intro V _ _ a ha i x hi
  exact riLinear_mean_of_first hfirst V a ha i x hi

end Parisi.RetentionIdentity.Proofs
