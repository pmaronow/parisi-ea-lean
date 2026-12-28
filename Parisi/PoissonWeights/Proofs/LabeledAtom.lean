module
public import Parisi.PoissonWeights.Statements.Reindex

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory OAI.IsingPerceptron
open scoped ENNReal

private lemma labeledLeafMass_singleton_apply (n : ℕ) (ω : LabeledTree n) (x : LabeledLeaf n) :
    labeledLeafMass n ω {x} = labeledLeafWeight n ω x := by
  rw [labeledLeafMass, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

private lemma labeledLeafLaw_singleton_of_total (n : ℕ) (ω : LabeledTree n) (x : LabeledLeaf n)
    (h0 : 0 < rawTreeTotal n (labeledTreeForget n ω))
    (hT : rawTreeTotal n (labeledTreeForget n ω) < ∞) :
    labeledLeafLaw n ω {x} = labeledLeafWeight n ω x / rawTreeTotal n (labeledTreeForget n ω) := by
  have huniv : labeledLeafMass n ω Set.univ = rawTreeTotal n (labeledTreeForget n ω) :=
    labeledLeafMass_univ n ω
  unfold labeledLeafLaw normalizeMass
  rw [huniv]
  split_ifs with hc
  · rw [Measure.smul_apply, smul_eq_mul, labeledLeafMass_singleton_apply, div_eq_mul_inv, mul_comm]
  · exact absurd ⟨h0, hT⟩ hc

public theorem LabeledAtom : Parisi.PoissonWeights.LabeledAtomStatement := by
  unfold Parisi.PoissonWeights.LabeledAtomStatement
  intro r ω h0 hT α
  exact labeledLeafLaw_singleton_of_total r (pack r ω) (encode r α) h0 hT

end Parisi.PoissonWeights.Proofs
