module
public import Parisi.GrowingComparison.Statements.Expectation

namespace Parisi.GrowingComparison.Proofs

open MeasureTheory

private lemma ambient_isProb (d : Dim) (L : Side) :
    IsProbabilityMeasure (Spatial.ambient d L) := by
  unfold Spatial.ambient Spatial.treeLaw Cascade.markedLaw
  infer_instance

private lemma integral_norm_le_of_prob {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (M : ℝ)
    (hM : ∀ x, ‖f x‖ ≤ M) : ‖∫ x, f x ∂μ‖ ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hM)
  simpa using h

public theorem gcIntegrate : Parisi.gcIntegrateStatement := by
  unfold Parisi.gcIntegrateStatement
  intro p d L hcyl haux
  unfold Parisi.gcRegular
  refine ⟨ambient_isProb d L, fun i B F hF => ?_⟩
  have := ambient_isProb d L
  unfold Parisi.gcCylinderAt at hcyl
  obtain ⟨hFm, ⟨M, hM⟩, hcont⟩ := hcyl F hF
  unfold Parisi.Spatial.auxFacts at haux
  obtain ⟨-, -, -, -, -, hmeasK, -, -⟩ := haux
  have hLaw : Measurable (Parisi.gcLaw p i B) :=
    (hmeasK (Parisi.torusK d L) (Spatial.amp d L i ∅) B).1
  refine ⟨fun ω => Integrable.of_bound hFm.aestronglyMeasurable M
    (ae_of_all _ fun σ => hM σ), ?_⟩
  have hg : Measurable (fun ω => ∫ σ, F σ ∂(replicas (Parisi.gcLaw p i B ω)).toMeasure) :=
    hcont.comp hLaw
  refine Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun ω => ?_)
  exact integral_norm_le_of_prob _ F M hM

end Parisi.GrowingComparison.Proofs
