module
public import Parisi.Directing.Statements.Moments

namespace Parisi.Directing.Proofs

open MeasureTheory

private lemma diag_one_integral [BorelSpace (Law Signed)]
    (g : C(Law Signed, ℝ)) (R : Law (Law Signed)) :
    ∫ M : Fin 1 → Law Signed, g (M 0) ∂(diagLaw 1 R).toMeasure =
      ∫ q, g q ∂R.toMeasure := by
  have hφ : Measurable (fun q : Law Signed => (fun _ : Fin 1 => q)) :=
    Measurable.of_eval (fun _ => measurable_id)
  have hf : Measurable (fun M : Fin 1 → Law Signed => g (M 0)) :=
    g.continuous.measurable.comp (measurable_pi_apply 0)
  rw [diagLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (hφ.aemeasurable) (hf.aestronglyMeasurable)]

public theorem DirProject : Parisi.DirProjectStatement := by
  intro _ Q Q' h
  unfold Parisi.WeakTests at h ⊢
  intro g
  have ht := h ⟨fun M => g (M 0), g.continuous.comp (continuous_apply 0)⟩
  simp only [ContinuousMap.coe_mk, diag_one_integral] at ht
  exact ht

end Parisi.Directing.Proofs
