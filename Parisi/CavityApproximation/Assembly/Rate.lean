module
public import Parisi.CavityApproximation.Statements.Rate
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

theorem caScale_of_definition : caScaleStatement := by
  intro p C n t x y h
  rw [add_sub_add_left_eq_sub]
  unfold caErr
  rw [mul_assoc (2 : ℝ) p.t C, show (4 : ℝ) = 2*2 by ring, mul_assoc]
  exact h

theorem caPairRate_of_square (ker : caKernelFactsStatement) (mom : caMomentsStatement)
    (mgf : caExpStatement) (vals : caValuesStatement) (pref : caPrefixStatement)
    (square : caSquareStatement) (li : caLogIntStatement) (young : caYoungStatement)
    (ld : caLogDistStatement) (weighted : caWeightedStatement) (lr : caLogRateStatement)
    (pv : caPrefixValueStatement) (sc : caScaleStatement) : caPairRateStatement := by
  intro p C hC P hP m n hn hnm h
  have hm := hn.trans hnm
  have hp := (ker p C m).2.2.2.2 P
  have moments := (mom m (caMix p P m) (p.t*C) (mgf p C hC P hP m) h).2
  have hsq := (square p C hC P hP m n hn hnm h).1
  rw [pv vals pref p C hC P hP m n hn hnm.le h, (vals p C hC P hP m hm h).2.2.2.2]
  exact sc p C n _ _ _ (lr li young ld weighted _ (caMix p P m) (caHead hnm.le h)
    (caM h) _ (n : ℝ) (Nat.cast_pos.mpr hn) (moments n hn (Fin.castLE hnm.le))
    (moments m hm id) hsq)

theorem caRate_of_pair (decay : caDecayStatement) (complete : caCompleteStatement)
    (pair : caPairRateStatement) : caRateStatement := by
  intro p C hC P hP
  have lim := fun h => complete (fun n => cavityN p P n h) (caErr p C) (decay p C)
    (fun m n hn hnm => pair p C hC P hP m n hn hnm h)
  exact ⟨fun h => (lim h).1, fun n hn h => (lim h).2 n hn⟩

end Parisi
