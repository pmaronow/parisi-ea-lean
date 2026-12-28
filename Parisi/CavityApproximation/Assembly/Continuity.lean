module
public import Parisi.CavityApproximation.Statements.Continuity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caDomination_of_rows (gauss : GaussianStatement) (ratio : caRatioStatement)
    (factor : caFactorLogStatement) (row : caRowBoundStatement) (box : caLogBoxStatement)
    (hint : caDomIntStatement) : caDominationStatement := by
  intro p C n hn h B hB
  refine ⟨hint gauss n (p.t*C) h, ?_⟩
  intro R hR z
  exact box ratio factor n hn h _ (caAct (B R) z) (row p C n R (B R) (hB.2 R hR) z)

theorem caInside_of_common (fac : caFactorsStatement) (fc : caFContinuousStatement)
    (ac : caActContinuousStatement) (dom : caDominationStatement) (dc : caDomContStatement)
    (realize : caRealizeStatement) (ker : caKernelFactsStatement) (eq : caInsideEqStatement) :
    caInsideStatement := by
  intro p C n hn h
  obtain ⟨B, hB⟩ := fac p C n
  obtain ⟨hi, hc⟩ := dc fc ac dom p C n hn h B hB
  apply hc.congr
  intro R hR
  exact (eq fc ac realize ker p C n hn h R (B R) (hB.2 R hR) (hi R hR)).2

theorem caFiniteContinuous_of_extension (closed : caGramClosedStatement) (inn : caInsideStatement)
    (extn : caExtendStatement) (weak : caWeakTestStatement) : caFiniteContinuousStatement := by
  intro p C n hn h
  obtain ⟨g, hg⟩ := extn C (closed C) _ (inn p C n hn h)
  exact weak C p n h g hg

theorem caContinuous_of_rate (rate : caRateStatement) (decay : caDecayStatement)
    (fin : caFiniteContinuousStatement) (uniform : caUniformContinuousLimitStatement) :
    caContinuousStatement := by
  intro p C hC h
  exact uniform _ {P : Law (Overlaps C) | GramLaw P} (fun n P => cavityN p P n h)
    (fun P => cavityI p P h) (caErr p C) (decay p C) (fun n hn => fin p C n hn h)
    (fun n hn P hP => (rate p C hC P hP).2 n hn h)

end Parisi
