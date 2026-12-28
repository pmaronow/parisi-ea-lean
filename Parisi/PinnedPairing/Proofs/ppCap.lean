module
public import Parisi.PinnedPairing.Statements.Expectations

namespace Parisi.PinnedPairing.Proofs

open MeasureTheory

private lemma ppCap_integral_le_two {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → ℝ) (h : ∀ a, g a ≤ 2) : ∫ a, g a ∂μ ≤ 2 := by
  by_cases hg : Integrable g μ
  · have hc : Integrable (fun _ : α => (2 : ℝ)) μ := integrable_const 2
    have := integral_mono hg hc (fun a => h a)
    simpa using this
  · rw [integral_undef hg]
    norm_num

private lemma ppCap_ambient_isProbability (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem ppCap : Parisi.ppCapStatement := by
  unfold Parisi.ppCapStatement
  intro d L p i n U _ _ hbound
  have hprob : IsProbabilityMeasure (Parisi.Spatial.ambient d L) :=
    ppCap_ambient_isProbability d L
  unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
  apply ppCap_integral_le_two
  intro ω
  apply ppCap_integral_le_two
  intro σ
  exact hbound σ

end Parisi.PinnedPairing.Proofs
