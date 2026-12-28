module
public import Parisi.FiniteRecursion.Statements.Scalar

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem gridPhi_eq_suffix (p : Parameters) (ν : OrderLaw) (L : List UnitQ) :
    gridPhi p ν L = smooth 0 (p.t * (suffix p ν L).1) (suffix p ν L).2 := rfl

theorem scalarExtension_of_cells (weak : ScalarWeakStatement) (term : ScalarTerminalStatement)
    (cell : CellRuleStatement) (gap : NoMassStatement) (first : FirstGapStatement)
    (fold : SuffixStatement) (start : ListStartStatement) : ScalarExtensionStatement := by
  intro p
  refine ⟨weak p, ?_⟩
  intro ν L ord full
  obtain ⟨fin, bounds, low⟩ := start p ν L ord full
  have h := fold term cell gap p ν fin L ord (full.mono fun _ hy => Or.inr hy)
  rw [gridPhi_eq_suffix, h]
  have c := cell p ν fin 0 _ 0 le_rfl bounds.1 bounds.2 (first ν _ low)
  rw [sub_zero] at c
  exact c

theorem atomSteps_of_cells (smoothOK : ScalarSmoothingStatement) (term : ScalarTerminalStatement)
    (cell : CellRuleStatement) (gap : NoMassStatement) (first : FirstGapStatement)
    (atom : AtomGapsStatement) : AtomStepsStatement := by
  intro p ν r q hq
  obtain ⟨fin, left, mid, right⟩ := atom gap first ν r q hq
  have c := cell p ν fin
  refine ⟨?_, ?_, ?_⟩
  · have h := c 0 _ 0 le_rfl (q 0).property.1 (q 0).property.2 left
    rw [sub_zero] at h
    exact h
  · intro i
    exact c _ _ _ (q i.castSucc).property.1 (hq.1 Fin.castSucc_lt_succ).le
      (q i.succ).property.2 (mid i)
  · have hi := (q (Fin.last r)).property
    rw [c _ 1 1 hi.1 hi.2 le_rfl right, term p ν]
    exact funext (smoothOK.1 _ (mul_nonneg p.ht.le (sub_nonneg.mpr hi.2)))

end Parisi.FiniteRecursion
