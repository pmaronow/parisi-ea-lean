module
public import Parisi.AtomicApproximation.Statements.Rounding
public import Parisi.Core.Interface

public section
open MeasureTheory Filter Set Topology
namespace Parisi.AtomicApproximation
open Cascade Contracts SpinGlass

theorem cellMass_of_round_cut (rounding : RoundMapStatement) (cut : CellCutStatement) :
    CellMassStatement := by
  intro ν n k
  rw [scalarTrialApproximation, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (rounding n).1 (measurableSet_le measurable_subtype_coe measurable_const)]
  exact congrArg ν.toMeasure (Set.ext (cut n k))

theorem endpointLaw_of_round (rounding : RoundMapStatement) : EndpointLawStatement := by
  intro ν hν n
  apply ProbabilityMeasure.toMeasure_injective
  have he : roundScalarOverlap n =ᵐ[ν.toMeasure] id :=
    hν.mono fun x hx => (rounding n).2.1 x hx
  rw [scalarTrialApproximation, ProbabilityMeasure.toMeasure_map, Measure.map_congr he,
    Measure.map_id]

theorem roundedApproximation_of_trials (grid : TrialGridStatement) (finite : TrialFiniteStatement)
    (tests : TrialTestsStatement) (weak : WeakLawsStatement) : RoundedApproximationStatement := by
  intro ν
  refine ⟨?_, ((weak.1 UnitQ).2 _ ν).mp (tests ν)⟩
  intro n
  obtain ⟨s, hs, ha⟩ := finite ν n
  refine ⟨s, fun x hx => (grid ν n).2.2.2 x ?_, ha⟩
  rw [← hs]
  exact hx

theorem density_of_rounded (approximation : RoundedApproximationStatement) :
    DensityStatement := by
  intro ν
  apply mem_closure_of_tendsto (approximation ν).2
  apply Eventually.of_forall
  intro d
  obtain ⟨s, _, ha⟩ := (approximation ν).1 d.val
  exact ⟨s, ha⟩

end Parisi.AtomicApproximation
