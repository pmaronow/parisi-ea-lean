module
public import Parisi.Chaining.Statements.Gaussian

namespace Parisi.Chaining.Proofs

open MeasureTheory ProbabilityTheory Parisi.Contracts Parisi.Local

private lemma lin_sub_apply {J : Type} [Fintype J] (a b g : J → ℝ) :
    lin a g - lin b g = lin (a - b) g := by
  unfold lin
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma lin_self_eq_sqNorm {J : Type} [Fintype J] (c : J → ℝ) :
    lin c c = sqNorm c := by
  unfold lin sqNorm
  simp only [pow_two]

public theorem ChainingIncrement : Parisi.ChainingIncrementStatement := by
  unfold Parisi.ChainingIncrementStatement
  intro hG J _ a b hL
  unfold Parisi.Contracts.GaussianStatement at hG
  have hmom : ∫ g, lin (a - b) g * lin (a - b) g ∂(iid J).toMeasure = lin (a - b) (a - b) :=
    (hG.2.2.2.1 J (a - b) (a - b)).2
  have hfun : (fun g => lin a g - lin b g) = lin (a - b) := by
    funext g
    exact lin_sub_apply a b g
  have hsq : (fun g => (lin a g - lin b g) ^ 2) = fun g => lin (a - b) g * lin (a - b) g := by
    funext g
    rw [lin_sub_apply, pow_two]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hL
  · rw [hsq, hmom, lin_self_eq_sqNorm]

end Parisi.Chaining.Proofs
