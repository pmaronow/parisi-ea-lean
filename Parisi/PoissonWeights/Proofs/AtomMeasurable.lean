module
public import Parisi.PoissonWeights.Statements.Normalize

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Cascade

private lemma nondegenerate_measurableSet {r : ℕ} (m : Fin r → ℝ)
    (hT : Measurable (totalMass m)) :
    MeasurableSet {ω : Forest r | totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞} :=
  (hT (measurableSet_singleton 0)).compl.inter (hT (measurableSet_singleton ∞)).compl

private lemma quotient_measurable {r : ℕ} (m : Fin r → ℝ) (α : Branches r)
    (hL : Measurable fun ω => leafMass m ω α) (hT : Measurable (totalMass m)) :
    Measurable fun ω => leafMass m ω α / totalMass m ω := by
  simp only [div_eq_mul_inv]
  exact hL.mul hT.inv

public theorem AtomMeasurable : Parisi.PoissonWeights.AtomMeasurableStatement := by
  intro r m α hL hT
  exact Measurable.ite (nondegenerate_measurableSet m hT)
    (quotient_measurable m α hL hT) measurable_const

end Parisi.PoissonWeights.Proofs
