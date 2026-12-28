module
public import Parisi.CavityEvaluation.Statements.Sample

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory

public theorem ceDominate : Parisi.ceDominateStatement := by
  intro X _ μ _ f g c hf hg hbound
  have hmajor : Integrable (fun x => c + g x) μ :=
    (integrable_const c).add hg
  have hfint : Integrable f μ := by
    refine Integrable.mono' hmajor hf.aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨hfint, ?_⟩
  have hle : ∫ x, f x ∂μ ≤ ∫ x, (c + g x) ∂μ :=
    integral_mono_ae hfint hmajor (by
      filter_upwards [hbound] with x hx
      exact hx.2)
  rw [integral_add (integrable_const c) hg] at hle
  simpa [integral_const, probReal_univ] using hle

end Parisi.CavityEvaluation.Proofs
