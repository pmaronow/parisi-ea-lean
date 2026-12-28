module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private theorem plAffineProd_nonneg {V : Type} [Fintype V] (a b h : V → ℝ)
    (ha : ∀ y, 0 < a y) : 0 ≤ Parisi.plAffineProd a b h := by
  unfold Parisi.plAffineProd Parisi.plAffine
  exact Finset.prod_nonneg fun y _ => mul_nonneg (ha y).le (Real.exp_pos _).le

private theorem plAffineMap_measurable {V : Type} [Fintype V] (a b : V → ℝ) :
    Measurable (Parisi.plAffineMap a b) := by
  apply Measurable.of_eval
  intro y
  unfold Parisi.plAffineMap
  fun_prop

public theorem plAffinePi : Parisi.plAffinePiStatement := by
  intro hMass hBox hInt hScalar hIid V _ a b ha
  show MeasurePreserving (Parisi.plAffineMap a b)
    (Parisi.plWeighted (Parisi.iid V).toMeasure (Parisi.plAffineProd a b))
    (Parisi.iid V).toMeasure
  have hstd : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  have := hstd
  have hnonneg : ∀ h : V → ℝ, 0 ≤ Parisi.plAffineProd a b h :=
    fun h => plAffineProd_nonneg a b h ha
  have hint : Integrable (Parisi.plAffineProd a b) (Parisi.iid V).toMeasure :=
    hInt hScalar hIid V a b ha
  have hbox : ∀ s : V → Set ℝ, (∀ y, MeasurableSet (s y)) →
      (Measure.map (Parisi.plAffineMap a b)
        (Parisi.plWeighted (Parisi.iid V).toMeasure (Parisi.plAffineProd a b)))
        (Set.pi Set.univ s) = ∏ y, Parisi.standard (s y) := by
    intro s hs
    have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
    rw [hMass (V → ℝ) (Parisi.iid V).toMeasure (Parisi.plAffineProd a b)
      (Parisi.plAffineMap a b) (plAffineMap_measurable a b) hnonneg hint
      (Set.pi Set.univ s) hS]
    rw [hBox hScalar hIid V a b ha s hs]
    rw [ENNReal.ofReal_prod_of_nonneg fun y _ => measureReal_nonneg]
    refine Finset.prod_congr rfl fun y _ => ?_
    exact ofReal_measureReal
  have hpi : Measure.map (Parisi.plAffineMap a b)
      (Parisi.plWeighted (Parisi.iid V).toMeasure (Parisi.plAffineProd a b)) =
      Measure.pi fun _ : V => Parisi.standard :=
    (Measure.pi_eq hbox).symm
  refine ⟨plAffineMap_measurable a b, ?_⟩
  exact hpi.trans (hIid V).symm

end Parisi.PinLikelihood.Proofs
