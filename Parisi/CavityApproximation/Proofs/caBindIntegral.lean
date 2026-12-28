module
public import Parisi.CavityApproximation.Statements.Kernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory

namespace Parisi.CavityApproximation.Proofs

private theorem bind_eq_comp_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (k : X → Measure Y) (hk : Measurable k) :
    (Kernel.mk k hk ∘ₖ Kernel.const Unit P.toMeasure) () = P.toMeasure.bind k := by
  rw [Kernel.comp_apply, Kernel.const_apply, Kernel.coe_mk]

public theorem caBindIntegral : Parisi.caBindIntegralStatement := by
  intro X Y _ _ P k hk _ f hf
  have hc := bind_eq_comp_apply P k hk
  have hf' : Integrable f ((Kernel.mk k hk ∘ₖ Kernel.const Unit P.toMeasure) ()) := by
    rw [hc]; exact hf
  have h1 : ∀ᵐ x ∂P.toMeasure, Integrable f (k x) := by
    have h := hf'.ae_of_comp
    rwa [Kernel.const_apply, Kernel.coe_mk] at h
  have h2 : Integrable (fun x => ∫ y, f y ∂k x) P.toMeasure := by
    have h := hf'.integral_comp
    rwa [Kernel.const_apply, Kernel.coe_mk] at h
  have h3 : (∫ y, f y ∂P.toMeasure.bind k) = ∫ x, ∫ y, f y ∂k x ∂P.toMeasure := by
    have h := Kernel.integral_comp (a := ()) hf'
    rw [hc, Kernel.const_apply, Kernel.coe_mk] at h
    exact h
  exact ⟨h1, h2, h3⟩

end Parisi.CavityApproximation.Proofs
