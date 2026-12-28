module
public import Parisi.PoissonWeights.Statements.Normalize

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory Parisi.Cascade
open scoped ENNReal

private lemma weightAtom_good (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r)
    (h : totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞) :
    (weights m ω).toMeasure {α} = leafMass m ω α / totalMass m ω := by
  have h1 : ∑' β, leafMass m ω β ≠ 0 := h.1
  have h2 : ∑' β, leafMass m ω β ≠ ∞ := h.2
  unfold weights
  rw [dite_eq_left_of_eq_true (eq_true h)]
  show (PMF.normalize (leafMass m ω) h1 h2).toMeasure {α} = leafMass m ω α / totalMass m ω
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton α), PMF.normalize_apply,
    div_eq_mul_inv]
  rfl

private lemma weightAtom_bad (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r)
    (h : ¬(totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞)) :
    (weights m ω).toMeasure {α} = (diracProba (fun _ : Fin r => 0)).toMeasure {α} := by
  unfold weights
  rw [dite_eq_right_of_eq_false (eq_false h)]

public theorem WeightAtom : Parisi.PoissonWeights.WeightAtomStatement := by
  intro r m ω α
  split_ifs with h
  · exact weightAtom_good r m ω α h
  · exact weightAtom_bad r m ω α h

end Parisi.PoissonWeights.Proofs
