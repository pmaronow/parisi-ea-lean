module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Set OAI.IsingPerceptron
open scoped ENNReal

private lemma slotMass_mass_singleton (r : ℕ) (T : LabeledTree r) (v : LabeledLeaf r) :
    labeledLeafMass r T {v} = labeledLeafWeight r T v := by
  rw [labeledLeafMass, withDensity_apply _ (measurableSet_singleton v), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma slotMass_law_singleton (r : ℕ) (T : LabeledTree r) (v : LabeledLeaf r)
    (h0 : 0 < labeledLeafMass r T univ) (h1 : labeledLeafMass r T univ < ∞) :
    labeledLeafLaw r T {v} = (labeledLeafMass r T univ)⁻¹ * labeledLeafWeight r T v := by
  unfold labeledLeafLaw normalizeMass
  simp only [h0, h1, true_and, ↓reduceIte]
  rw [Measure.smul_apply, smul_eq_mul, slotMass_mass_singleton]

public theorem SlotMass : Parisi.CascadeSamples.SlotMassStatement := by
  intro r T h0 h1 α
  rw [slotMass_law_singleton r T (label r α) h0 h1, div_eq_mul_inv, mul_comm]

end Parisi.CascadeSamples.Proofs
