module
public import Parisi.PinProducts.Statements.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure

namespace Parisi.PinProducts.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  unfold Parisi.iid
  show Measure.infinitePi (fun _ : I => gaussianReal 0 1) = _
  rw [Measure.infinitePi_eq_pi]

private lemma integrable_prod_pi (I : Type) [Fintype I] (f : I → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (gaussianReal 0 1)) :
    Integrable (fun z : I → ℝ => ∏ i, f i (z i)) (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
  Integrable.fintype_prod hf

private lemma integral_prod_pi (I : Type) [Fintype I] (f : I → ℝ → ℝ) :
    (∫ z, ∏ i, f i (z i) ∂(Measure.pi (fun _ : I => gaussianReal 0 1))) =
      ∏ i, ∫ x, f i x ∂(gaussianReal 0 1) :=
  integral_fintype_prod_eq_prod (E := fun _ : I => ℝ) (fun i x => f i x)
    (μ := fun _ : I => gaussianReal 0 1)

public theorem PPGIid : Parisi.PPGIidStatement := by
  unfold Parisi.PPGIidStatement
  intro I _ f u hf
  have hf' : ∀ i, Integrable (f i) (gaussianReal 0 1) := fun i => (hf i).1
  have hu : ∀ i, (∫ x, f i x ∂(gaussianReal 0 1)) = u i := fun i => (hf i).2
  rw [iid_toMeasure_eq_pi I]
  refine ⟨integrable_prod_pi I f hf', ?_⟩
  rw [integral_prod_pi I f]
  exact Finset.prod_congr rfl (fun i _ => hu i)

end Parisi.PinProducts.Proofs
