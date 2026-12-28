module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Filter Set Topology TopologicalSpace

public theorem pcRefine : Parisi.pcRefineStatement := by
  intro p d _hPol hT u

  have hPM : PseudoMetrizableSpace (SpinGlass.DisorderState d.val) := inferInstance
  have hSep : SeparableSpace (SpinGlass.DisorderState d.val) := inferInstance
  have hOpen : OpensMeasurableSpace (SpinGlass.DisorderState d.val) := inferInstance
  let F : ℕ → SpinGlass.JointLaw d.val := fun m =>
    SpinGlass.liftedTorusLaw (Parisi.pcB d (u m + 1)) p.t p.γ
  have hS : IsTightMeasureSet
      {((μ : ProbabilityMeasure (SpinGlass.DisorderState d.val)) :
        Measure (SpinGlass.DisorderState d.val)) | μ ∈ range F} := by
    refine IsTightMeasureSet.subset hT ?_
    rintro _ ⟨μ, ⟨m, rfl⟩, rfl⟩
    exact ⟨u m + 1, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet (S := range F) hS
  obtain ⟨Q, -, j, hj, hconv⟩ :=
    hcompact.tendsto_subseq (x := F) fun m => subset_closure (mem_range_self m)
  exact ⟨j, Q, hj, hconv⟩

end Parisi.PeriodicCompactness.Proofs
