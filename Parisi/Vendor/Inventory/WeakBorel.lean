module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public section

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Parisi.Inventory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

private def measurableNeighborhood (x : X) : Filter X where
  sets := {s | ∃ t ∈ 𝓝 x, MeasurableSet t ∧ t ⊆ s}
  univ_sets := ⟨univ, univ_mem, MeasurableSet.univ, Subset.rfl⟩
  sets_of_superset := by
    rintro a b ⟨t, ht, mt, ha⟩ hab
    exact ⟨t, ht, mt, ha.trans hab⟩
  inter_sets := by
    rintro a b ⟨s, hs, ms, ha⟩ ⟨t, ht, mt, hb⟩
    exact ⟨s ∩ t, inter_mem hs ht, ms.inter mt, inter_subset_inter ha hb⟩

theorem weakOpens [OpensMeasurableSpace X] [SecondCountableTopology (ProbabilityMeasure X)] :
    OpensMeasurableSpace (ProbabilityMeasure X) := by
  refine opensMeasurableSpace_iff_forall_measurableSet.mpr ?_
  intro s hs
  have h : ∀ μ ∈ s, ∃ t ∈ 𝓝 μ, MeasurableSet t ∧ t ⊆ s := by
    intro μ hμ
    have hlim : Tendsto id (measurableNeighborhood μ) (𝓝 μ) := by
      refine ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr ?_
      intro f
      let e := fun ν : ProbabilityMeasure X ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂ν
      have me : Measurable e :=
        (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
          (show Measurable (fun ν : ProbabilityMeasure X ↦ ν.toMeasure) from measurable_subtype_coe)
      have ce : Continuous e := ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f
      refine tendsto_nhds.mpr ?_
      intro U hU hu
      exact ⟨e ⁻¹' U, (hU.preimage ce).mem_nhds hu, me hU.measurableSet, Subset.rfl⟩
    exact hlim (hs.mem_nhds hμ)
  choose U hU mU sub using h
  obtain ⟨t, ht, hcov⟩ := (IsLindelof.of_coe (s := s)).elim_nhds_subcover' U hU
  have heq : s = ⋃ x ∈ t, U x x.property :=
    Subset.antisymm hcov (iUnion₂_subset fun x _ ↦ sub x x.property)
  rw [heq]
  exact MeasurableSet.biUnion ht (fun x _ ↦ mU x x.property)

theorem weakOpenMass [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {s : Set X} (hs : IsOpen s) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦ μ.toMeasure s) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun μ ↦
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (α := ProbabilityMeasure X)
      (x := 𝓝 μ)) hs

theorem weakBorel [BorelSpace X] [HasOuterApproxClosed X]
    [SecondCountableTopology (ProbabilityMeasure X)] :
    BorelSpace (ProbabilityMeasure X) := by
  have := weakOpens (X := X)
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  suffices h : @Measurable (ProbabilityMeasure X) (Measure X) (borel _) _
      (fun μ ↦ μ.toMeasure) by
    exact h.comap_le
  let : MeasurableSpace (ProbabilityMeasure X) := borel _
  have : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro s hs
  exact (weakOpenMass (X := X) hs).measurable

theorem compactLawPolish [BorelSpace X] [CompactSpace X] [MetrizableSpace X] :
    PolishSpace (ProbabilityMeasure X) := by
  let := metrizableSpaceMetric X
  let := metrizableSpaceMetric (ProbabilityMeasure X)
  infer_instance

theorem compactLawBorel [BorelSpace X] [CompactSpace X] [MetrizableSpace X] :
    BorelSpace (ProbabilityMeasure X) := by
  have := compactLawPolish (X := X)
  exact weakBorel

end Parisi.Inventory
