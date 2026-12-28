module
public import Parisi.CavityEvaluation.Statements.Fiber

open MeasureTheory

namespace Parisi.CavityEvaluation.Proofs

private lemma ceIntegrateLine_integral_affine (ν : Law ℝ) (f : ℝ → ℝ)
    (hf : Integrable f ν.toMeasure) (m c : ℝ) :
    ∫ y, (m + c * (f y - ∫ t, f t ∂ν.toMeasure)) ∂ν.toMeasure = m := by
  have hcf : Integrable (fun y => f y - ∫ t, f t ∂ν.toMeasure) ν.toMeasure :=
    hf.sub (integrable_const _)
  rw [integral_add (integrable_const m) (hcf.const_mul c), integral_const_mul,
    integral_sub hf (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

public theorem ceIntegrateLine : Parisi.ceIntegrateLineStatement := by
  intro ν f g hf hg m c hle
  have hcf : Integrable (fun y => f y - ∫ t, f t ∂ν.toMeasure) ν.toMeasure :=
    hf.sub (integrable_const _)
  have hlow : Integrable (fun y => m + c * (f y - ∫ t, f t ∂ν.toMeasure)) ν.toMeasure :=
    (integrable_const m).add (hcf.const_mul c)
  have hmono : ∫ y, (m + c * (f y - ∫ t, f t ∂ν.toMeasure)) ∂ν.toMeasure
      ≤ ∫ y, g y ∂ν.toMeasure :=
    integral_mono hlow hg hle
  rw [ceIntegrateLine_integral_affine ν f hf m c] at hmono
  exact hmono

end Parisi.CavityEvaluation.Proofs
