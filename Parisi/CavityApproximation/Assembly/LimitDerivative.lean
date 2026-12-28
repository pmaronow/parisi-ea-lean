module
public import Parisi.CavityApproximation.Statements.LimitDerivative

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caDerivativePairs_of_forward (fin : caFiniteSmoothStatement) (pair : caPairRateStatement)
    (quad : caQuadUpperStatement) (forward : caForwardStatement) (compare : caSlopeCompareStatement) :
    caDerivativePairsStatement := by
  intro p C hC P hP m n hn hnm x u hu
  have hf := fin p C hC P hP
  have hp := pair p C hC P hP m n hn hnm
  exact compare _ _ x u _ hu (forward quad _ (hf n hn).1 x u hu)
    (forward quad _ (hf m (hn.trans hnm)).1 x u hu) (hp (x+u)) (hp x)

theorem caSmooth_of_derivativePairs (fin : caFiniteSmoothStatement) (rate : caRateStatement)
    (decay : caDecayStatement) (pairs : caDerivativePairsStatement) (cauchy : caDCauchyStatement)
    (uniform : caDUniformStatement) (identify : caIdentifyStatement) (closed : caDClosedStatement) :
    caSmoothStatement := by
  intro p C hC P hP
  have hf := fun n hn => (fin p C hC P hP n hn).1
  have hc := cauchy (fun n => deriv (cavityN p P n)) (caErr p C) (decay p C) (pairs p C hC P hP)
  obtain ⟨d, hd⟩ := uniform _ hc
  obtain ⟨diff, eq⟩ := identify _ _ d hf (rate p C hC P hP).1 hd
  refine ⟨diff, ?_⟩
  rw [eq]
  exact closed _ _ hd (fun n hn => (hf n hn).2)

end Parisi
