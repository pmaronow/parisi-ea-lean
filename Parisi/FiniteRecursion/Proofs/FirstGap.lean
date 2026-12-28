module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Set

private lemma lower_set_null (ν : Parisi.OrderLaw) (u s : ℝ) (hsu : s < u)
    (h : ∀ᵐ y ∂ν.toMeasure, u ≤ y.val) :
    ν.toMeasure {x : Parisi.UnitQ | x.val ≤ s} = 0 := by
  refine measure_mono_null (t := {x : Parisi.UnitQ | ¬ (u ≤ x.val)}) ?_ (ae_iff.mp h)
  intro x hx hu
  simp only [Set.mem_ofPred_eq] at hx
  exact absurd (lt_of_lt_of_le hsu hu) (not_lt.mpr hx)

public theorem FirstGap : Parisi.FiniteRecursion.FirstGapStatement := by
  intro ν u h s hs
  have hsu : s < u := (Set.mem_Ico.mp hs).2
  rw [Parisi.FiniteRecursion.cumulative, measureReal_def, lower_set_null ν u s hsu h,
    ENNReal.toReal_zero]

end Parisi.FiniteRecursion.Proofs
