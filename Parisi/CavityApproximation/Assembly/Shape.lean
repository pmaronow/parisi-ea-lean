module
public import Parisi.CavityApproximation.Statements.Shape

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caFiniteShape_of_reflection (ker : caKernelFactsStatement) (mgf : caExpStatement)
    (mom : caMomentsStatement) (vals : caValuesStatement) (neg : caNegationStatement)
    (avg : caAvgIntegralStatement) (coord : caRatioMeanStatement) (mean : caMeanUpperStatement)
    (logInt : caLogIntStatement) (tangent : caLogTangentStatement)
    (single : caSingleFlipStatement) (recip : caReciprocalStatement) (factor : caFactorLogStatement)
    (flip : caFlipStatement) (symm : caReflectIntegralStatement) : caFiniteShapeStatement := by
  intro p C hC P hP n hn h
  have hp := (ker p C n).2.2.2.2 P
  have he := mgf p C hC P hP n
  have hb : caBoth (caMix p P n) (caM h) (caK (p.t*C)) :=
    (mom n _ _ he h).2 n hn id
  have ha := mean avg coord n hn _ _ he h
  have hu := tangent _ (caMix p P n) (caM h) (p.t*C/2) hb.2.1 ha.1
    (logInt _ _ _ _ hb) ha.2
  have hv := vals p C hC P hP n hn
  obtain ⟨hl, heven⟩ := symm n (caMix p P n) h (neg p C P hP n) (hv h).1
    (flip single recip factor n hn h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hl.trans_eq (hv h).2.2.2.1.symm
  · exact (hv h).2.2.2.2.trans_le (add_le_add_right hu _)
  · exact (hv (-h)).2.2.2.1.trans (heven.trans (hv h).2.2.2.1.symm)

theorem caShape_of_finite (rate : caRateStatement) (fin : caFiniteShapeStatement)
    (pass : caShapeLimitStatement) : caShapeStatement := by
  intro p C hC P hP
  exact pass (cavityN p P) (cavityI p P) (p.t*C) (rate p C hC P hP).1 (fin p C hC P hP)

end Parisi
