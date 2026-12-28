module
public import Parisi.Regression.Statements.Fluctuation
public import Mathlib.MeasureTheory.Function.L2Space

namespace Parisi.Regression.Proofs

private theorem centralSquare_aux {X : Type} [MeasurableSpace X] (P : Parisi.Law X)
    (f : X → ℝ) (hf : Measurable f)
    (hf2 : MeasureTheory.Integrable (fun x => f x ^ 2) P.toMeasure) :
    MeasureTheory.Integrable f P.toMeasure ∧
    MeasureTheory.Integrable (fun x => (f x - ∫ y, f y ∂P.toMeasure) ^ 2) P.toMeasure ∧
    (∫ x, (f x - ∫ y, f y ∂P.toMeasure) ^ 2 ∂P.toMeasure) = Parisi.varOf P f := by
  have hmem : MeasureTheory.MemLp f 2 P.toMeasure :=
    (MeasureTheory.memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have hf1 : MeasureTheory.Integrable f P.toMeasure := hmem.integrable (by norm_num)
  have hfun : (fun x => (f x - ∫ y, f y ∂P.toMeasure) ^ 2)
      = fun x => (f x ^ 2 - (2 * ∫ y, f y ∂P.toMeasure) * f x)
          + (∫ y, f y ∂P.toMeasure) ^ 2 := by
    funext x
    ring
  have hlin : MeasureTheory.Integrable
      (fun x => (f x ^ 2 - (2 * ∫ y, f y ∂P.toMeasure) * f x)) P.toMeasure :=
    hf2.sub (hf1.const_mul _)
  have hint : MeasureTheory.Integrable (fun x => (f x - ∫ y, f y ∂P.toMeasure) ^ 2)
      P.toMeasure := by
    rw [hfun]
    exact hlin.add (MeasureTheory.integrable_const _)
  refine ⟨hf1, hint, ?_⟩
  rw [hfun, MeasureTheory.integral_add hlin (MeasureTheory.integrable_const _),
    MeasureTheory.integral_sub hf2 (hf1.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  simp only [MeasureTheory.probReal_univ, one_smul, Parisi.varOf]
  ring

public theorem RegCentralSquare : Parisi.RegCentralSquareStatement := by
  intro X inst P f hf hf2
  exact centralSquare_aux P f hf hf2

end Parisi.Regression.Proofs
