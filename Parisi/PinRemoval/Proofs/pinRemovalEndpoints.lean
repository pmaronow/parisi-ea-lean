module
public import Parisi.PinRemoval.Statements.Marks

namespace Parisi.PinRemoval.Proofs

open MeasureTheory Parisi.Local

private lemma heatPoint_zero_eq {I : Type} (v w : I → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (z : I → ℝ) : heatPoint v w 0 z = fun i => v i * z i := by
  funext i
  rcases hv i with h | h <;> simp [heatPoint, h]

private lemma heatPoint_one_eq {I : Type} (v w : I → ℝ) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (z : I → ℝ) : heatPoint v w 1 z = fun i => w i * z i := by
  funext i
  rcases hw i with h | h <;> simp [heatPoint, h]

private lemma measurable_scaled {I : Type} (H : (I → ℝ) → ℝ) (hH : Measurable H) (u : I → ℝ) :
    Measurable (fun y : I → ℝ => H (fun i => u i * y i)) := by
  refine hH.comp (Measurable.of_eval fun i => ?_)
  exact measurable_const.mul (measurable_pi_apply i)

private lemma integral_iid_eq_integral_map {I Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Ω → I → ℝ) (H : (I → ℝ) → ℝ) (hπ : Measurable π)
    (hmap : μ.map π = (iid I).toMeasure) (hH : Measurable H) (u : I → ℝ) :
    ∫ z, H (fun i => u i * z i) ∂(iid I).toMeasure
      = ∫ m, H (fun i => u i * π m i) ∂μ := by
  rw [← hmap]
  exact integral_map hπ.aemeasurable (measurable_scaled H hH u).aestronglyMeasurable

public theorem pinRemovalEndpoints : Parisi.pinRemovalEndpointsStatement := by
  intro I Ω _ μ π v w H hπ hmap hH _ hv hw
  have e0 : Parisi.Local.heatMean v w H 0
      = ∫ z, H (fun i => v i * z i) ∂(iid I).toMeasure := by
    simp only [Parisi.Local.heatMean, heatPoint_zero_eq v w hv]
  have e1 : Parisi.Local.heatMean v w H 1
      = ∫ z, H (fun i => w i * z i) ∂(iid I).toMeasure := by
    simp only [Parisi.Local.heatMean, heatPoint_one_eq v w hw]
  exact ⟨e0.trans (integral_iid_eq_integral_map μ π H hπ hmap hH v),
    e1.trans (integral_iid_eq_integral_map μ π H hπ hmap hH w)⟩

end Parisi.PinRemoval.Proofs
