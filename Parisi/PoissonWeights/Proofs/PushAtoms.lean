module
public import Parisi.PoissonWeights.Statements.Reindex

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory OAI.IsingPerceptron
open Cascade

private lemma encode_measurable (r : ℕ) : Measurable (encode r) :=
  measurable_of_countable _

private lemma map_encode_singleton (r : ℕ) (μ : Measure (Branches r)) (β : LabeledLeaf r) :
    μ.map (encode r) {β} = μ {(encode r).symm β} := by
  rw [Measure.map_apply (encode_measurable r) (measurableSet_singleton β)]
  congr 1
  ext α
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact (encode r).eq_symm_apply.symm

public theorem PushAtoms : Parisi.PoissonWeights.PushAtomsStatement := by
  intro r w ω hw
  refine ⟨encode_measurable r, ?_⟩
  apply Measure.ext_of_singleton
  intro β
  rw [map_encode_singleton, hw ((encode r).symm β), Equiv.apply_symm_apply]

end Parisi.PoissonWeights.Proofs
