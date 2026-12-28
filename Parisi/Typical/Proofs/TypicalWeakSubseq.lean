module
public import Parisi.Typical.Statements.Empirical
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Bases

namespace Parisi.Typical.Proofs

open MeasureTheory Filter Topology TopologicalSpace

private theorem separableSpace_of_compact_metrizable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : SeparableSpace X := by
  have : PseudoMetrizableSpace X := inferInstance
  have : SecondCountableTopology X := inferInstance
  exact inferInstance

private theorem exists_weak_subseq (X : Type) [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [MetrizableSpace X] (P : ℕ → ProbabilityMeasure X) :
    ∃ (φ : ℕ → ℕ) (Θ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (P ∘ φ) atTop (𝓝 Θ) := by
  have : SeparableSpace X := separableSpace_of_compact_metrizable X
  have : MetrizableSpace (ProbabilityMeasure X) := inferInstance
  have hK : IsCompact (Set.univ : Set (ProbabilityMeasure X)) := isCompact_univ
  obtain ⟨Θ, -, φ, hφ, ht⟩ := hK.tendsto_subseq (x := P) (fun n => Set.mem_univ _)
  exact ⟨φ, Θ, hφ, ht⟩

public theorem TypicalWeakSubseq : Parisi.TypicalWeakSubseqStatement := by
  intro X _ _ _ _ _ P
  obtain ⟨φ, Θ, hφ, hlim⟩ := exists_weak_subseq X P
  refine ⟨φ, Θ, hφ, fun f => ?_⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.mkOfCompact f)
  exact h

end Parisi.Typical.Proofs
