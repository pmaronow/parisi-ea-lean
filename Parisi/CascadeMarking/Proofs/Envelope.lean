module
public import Parisi.CascadeMarking.Statements.Moments
public import Mathlib.MeasureTheory.Integral.Pi

namespace Parisi.CascadeMarking.Proofs

public theorem Envelope : Parisi.CascadeMarking.EnvelopeStatement := by
  unfold Parisi.CascadeMarking.EnvelopeStatement
  intro r T _ ν X hX
  obtain ⟨hXm, A, g, hg, hbound⟩ := hX
  have hint : MeasureTheory.Integrable
      (fun x : Fin r → T => ∏ i, Real.exp (g i (x i)))
      (MeasureTheory.Measure.pi fun i => (ν i).toMeasure) :=
    MeasureTheory.Integrable.fintype_prod (f := fun i y => Real.exp (g i y))
      (fun i => (hg i).2.2)
  have hint2 : MeasureTheory.Integrable
      (fun x : Fin r → T => Real.exp A * ∏ i, Real.exp (g i (x i)))
      (MeasureTheory.Measure.pi fun i => (ν i).toMeasure) :=
    hint.const_mul (Real.exp A)
  refine MeasureTheory.Integrable.mono' hint2 ?_ ?_
  · exact (Real.measurable_exp.comp hXm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    have key : Real.exp (X y) ≤ Real.exp (A + ∑ i, g i (y i)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hbound y))
    rw [Real.exp_add, Real.exp_sum] at key
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact key

end Parisi.CascadeMarking.Proofs
