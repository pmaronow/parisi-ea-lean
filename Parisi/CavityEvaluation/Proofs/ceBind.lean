module
public import Parisi.CavityEvaluation.Statements.Transfer
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory ProbabilityTheory

private lemma ceBind_comp_const_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (K : Kernel X Y) :
    (K ∘ₖ Kernel.const Unit μ) () = μ.bind ⇑K := by
  rw [Kernel.comp_apply, Kernel.const_apply]

private lemma ceBind_norm_integral_eq {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (k : X → Measure Y) (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (x : X) :
    ∫ y, ‖f y‖ ∂k x = ∫ y, f y ∂k x := by
  congr 1
  funext y
  exact Real.norm_of_nonneg (hf0 y)

public theorem ceBind : Parisi.ceBindStatement := by
  intro X Y _ _ μ k hk f hf hf0
  have hA : AEStronglyMeasurable f (μ.bind k) := hf.aestronglyMeasurable
  have hiff0 := MeasureTheory.Measure.integrable_comp_iff
    (κ := (⟨k, hk⟩ : Kernel X Y)) (μ := μ) (f := f) hA
  have hiff : Integrable f (μ.bind k) ↔
      (∀ᵐ x ∂μ, Integrable f (k x)) ∧ Integrable (fun x => ∫ y, f y ∂k x) μ := by
    have hfun : (fun x => ∫ y, ‖f y‖ ∂k x) = (fun x => ∫ y, f y ∂k x) :=
      funext fun x => ceBind_norm_integral_eq k f hf0 x
    rw [← hfun]
    exact hiff0
  refine ⟨hiff, fun hint => ?_⟩
  have h2 : Integrable f (((⟨k, hk⟩ : Kernel X Y) ∘ₖ Kernel.const Unit μ) ()) := by
    rw [ceBind_comp_const_eq]
    exact hint
  have h3 := Kernel.integral_comp h2
  rw [ceBind_comp_const_eq] at h3
  exact h3

end Parisi.CavityEvaluation.Proofs
