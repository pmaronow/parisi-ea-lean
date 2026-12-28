module
public import Parisi.CavityApproximation.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caMoments_of_bounds (ratio : caRatioStatement) (coord : caCoordinateStatement)
    (recip : caReciprocalStatement) (jensen : caJensenStatement) (avg : caAvgBoundStatement)
    (emp : caEmpiricalStatement) : caMomentsStatement := by
  intro m μ v he h
  have hc := coord ratio m μ v he h
  exact ⟨hc, emp recip jensen avg m μ h (caK v) hc⟩

theorem caSample_of_moments (mom : caMomentsStatement) (factor : caFactorLogStatement)
    (hint : caLogIntStatement) (sample : caSampleIntStatement) : caSampleStatement := by
  intro n hn μ _ v he h
  exact sample factor hint n hn μ h (caK v) ((mom n μ v he h).2 n hn id)

end Parisi
