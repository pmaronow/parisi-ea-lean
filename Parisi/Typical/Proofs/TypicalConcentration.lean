module
public import Parisi.Typical.Statements.Geometry
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Semicontinuity.Basic

namespace Parisi.Typical.Proofs

open MeasureTheory Filter Topology

private lemma open_mass_lowerSemicontinuous {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {G : Set Ω} (hG : IsOpen G) :
    LowerSemicontinuous (fun P : ProbabilityMeasure Ω => (P : Measure Ω) G) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro P
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μs := id) tendsto_id hG

private lemma concentrated_eq_mass_le_zero {Ω : Type} [MeasurableSpace Ω] (s : Set Ω) :
    {P : ProbabilityMeasure Ω | ∀ᵐ R ∂(P : Measure Ω), R ∈ s} =
      {P : ProbabilityMeasure Ω | (P : Measure Ω) sᶜ ≤ 0} := by
  ext P
  change (∀ᵐ R ∂(P : Measure Ω), R ∈ s) ↔ (P : Measure Ω) sᶜ ≤ 0
  rw [ae_iff, nonpos_iff_eq_zero]
  exact Iff.rfl

private lemma concentrated_isClosed {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] (s : Set Ω) (hs : IsClosed s) :
    IsClosed {P : ProbabilityMeasure Ω | ∀ᵐ R ∂(P : Measure Ω), R ∈ s} := by
  rw [concentrated_eq_mass_le_zero s]
  exact (open_mass_lowerSemicontinuous hs.isOpen_compl).isClosed_preimage 0

public theorem TypicalConcentration : Parisi.TypicalConcentrationStatement := by
  unfold Parisi.TypicalConcentrationStatement
  intro c s hs
  exact concentrated_isClosed s hs

end Parisi.Typical.Proofs
