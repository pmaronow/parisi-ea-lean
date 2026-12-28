module
public import Parisi.Typical.Statements.Empirical

namespace Parisi.Typical.Proofs

open MeasureTheory TopologicalSpace
open scoped ENNReal

private noncomputable def empMeasure {X : Type} [MeasurableSpace X] {V : Type} [Fintype V]
    (z : V → X) : Measure X :=
  ((Fintype.card V : ℝ≥0∞))⁻¹ • ∑ i, Measure.dirac (z i)

private theorem card_inv_mul_card (V : Type) [Fintype V] [Nonempty V] :
    ((Fintype.card V : ℝ≥0∞))⁻¹ * (Fintype.card V : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel
    (by exact_mod_cast (Fintype.card_pos (α := V)).ne')
    (ENNReal.natCast_ne_top _)

private theorem empMeasure_isProbability {X : Type} [MeasurableSpace X] {V : Type} [Fintype V]
    [Nonempty V] (z : V → X) : IsProbabilityMeasure (empMeasure z) := by
  constructor
  unfold empMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact card_inv_mul_card V

private theorem integrable_dirac_point {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] (f : C(X, ℝ)) (a : X) :
    Integrable (fun x => f x) (Measure.dirac a) :=
  integrable_dirac (lt_top_iff_ne_top.mpr enorm_ne_top)

private theorem integral_empMeasure {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] {V : Type} [Fintype V] [Nonempty V] (z : V → X)
    (f : C(X, ℝ)) :
    ∫ x, f x ∂(empMeasure z) = mean (fun i => f (z i)) := by
  unfold empMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mean,
      div_eq_inv_mul]
  · intro i _
    exact integrable_dirac_point f (z i)

public theorem TypicalFiniteLaw : Parisi.TypicalFiniteLawStatement := by
  intro X _ _ _ _ _ V _ _ z
  refine ⟨⟨empMeasure z, empMeasure_isProbability z⟩, fun f => ?_⟩
  exact (integral_empMeasure z f).symm

end Parisi.Typical.Proofs
