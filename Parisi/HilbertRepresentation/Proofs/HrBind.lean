module
public import Parisi.HilbertRepresentation.Statements.Sampling

namespace Parisi.HilbertRepresentation.Proofs

open MeasureTheory OverlapPaper

private lemma hrKernel_apply_eq_sampling (G : Parisi.Law Parisi.Hilbert)
    {S : Set (ℕ → ℕ → ℝ)} (ha : Measurable Parisi.hrGram) (hS : MeasurableSet S) :
    Parisi.hrKernel G S = iidSamplingKernel Parisi.Hilbert G (Parisi.hrGram ⁻¹' S) := by
  unfold Parisi.hrKernel
  rw [Measure.map_apply ha hS]
  rfl

public theorem HrBind : Parisi.HrBindStatement := by
  intro ha hk D
  refine Measure.ext fun S hS => ?_
  have hf : Measurable (fun p : Parisi.Law Parisi.Hilbert × (ℕ → Parisi.Hilbert) =>
      Parisi.hrGram p.2) :=
    ha.comp measurable_snd
  have hT : MeasurableSet ((fun p : Parisi.Law Parisi.Hilbert × (ℕ → Parisi.Hilbert) =>
      Parisi.hrGram p.2) ⁻¹' S) :=
    hf hS
  rw [Measure.bind_apply hS hk.aemeasurable, Measure.map_apply hf hS, randomSamplingLaw,
    Measure.compProd_apply hT]
  refine lintegral_congr fun G => ?_
  exact hrKernel_apply_eq_sampling G ha hS

end Parisi.HilbertRepresentation.Proofs
