module
public import Parisi.Replicas.Statements.Mixture
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.Replicas.Proofs

open MeasureTheory ProbabilityTheory

public theorem RepBind : Parisi.RepBindStatement := by
  intro X Y _ _ P K hK f hf hint

  let κ : Kernel X Y := ⟨fun x => (K x).toMeasure, measurable_subtype_coe.comp hK⟩
  have : IsMarkovKernel κ := ⟨fun x => (K x).2⟩

  have hbind : P.toMeasure.bind (fun x => (K x).toMeasure)
      = (κ ∘ₖ Kernel.const Unit P.toMeasure) () :=
    (Measure.comp_eq_comp_const_apply (κ := κ) (μ := P.toMeasure)).symm
  have hcomp : Integrable f ((κ ∘ₖ Kernel.const Unit P.toMeasure) ()) := by
    rw [← hbind]; exact hint

  have hmeas : Measurable (fun x => ∫ y, f y ∂(K x).toMeasure) :=
    (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

  have hout : Integrable (fun x => ∫ y, f y ∂(K x).toMeasure) P.toMeasure := by
    have h := hcomp.integral_comp
    rw [Kernel.const_apply] at h
    exact h

  have heq : (∫ y, f y ∂(P.toMeasure.bind fun x => (K x).toMeasure))
      = ∫ x, ∫ y, f y ∂(K x).toMeasure ∂P.toMeasure := by
    rw [hbind, Kernel.integral_comp hcomp, Kernel.const_apply]
    rfl
  exact ⟨hmeas, hout, heq⟩

end Parisi.Replicas.Proofs
