module
public import Parisi.Heat.Statements.Product

namespace Parisi.Heat.Proofs

open MeasureTheory Filter Topology
open Parisi.Local

private lemma abs_coord_le_norm {I : Type} [Fintype I] (q : I → ℝ) (j : I) :
    |q j| ≤ ‖q‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm q j

private lemma heatPoint_diag_continuous {I : Type} [Fintype I] (z : I → ℝ) :
    Continuous (fun q : I → ℝ => heatPoint q q 0 z) := by
  unfold heatPoint
  fun_prop

private lemma heatPoint_gauss_continuous {I : Type} [Fintype I] (q : I → ℝ) :
    Continuous (fun z : I → ℝ => heatPoint q q 0 z) := by
  unfold heatPoint
  fun_prop

private lemma slice_continuous {I : Type} [Fintype I] (g : (I → ℝ) → ℝ)
    (hg : Continuous g) (q : I → ℝ) :
    Continuous (fun z : I → ℝ => g (heatPoint q q 0 z)) :=
  hg.comp (heatPoint_gauss_continuous q)

private lemma slice_integrable {I : Type} [Fintype I] (g : (I → ℝ) → ℝ)
    (hg : Continuous g) (hbox : Parisi.Heat.boxControl g) (q : I → ℝ) :
    Integrable (fun z => g (heatPoint q q 0 z)) (iid I).toMeasure := by
  obtain ⟨B, hBint, hB⟩ := hbox (‖q‖ + 1) (by positivity)
  refine Integrable.mono' hBint (slice_continuous g hg q).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine hB q (fun j => ?_) z
  have h1 := abs_coord_le_norm q j
  linarith

public theorem BoxContinuity : Parisi.Heat.BoxContinuityStatement := by
  unfold Parisi.Heat.BoxContinuityStatement
  intro I _ g hg hbox
  unfold Parisi.Heat.regular
  refine ⟨?_, fun q => slice_integrable g hg hbox q⟩
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨B, hBint, hB⟩ := hbox (‖q₀‖ + 1) (by positivity)
  show ContinuousAt (fun q : I → ℝ => ∫ z, g (heatPoint q q 0 z) ∂(iid I).toMeasure) q₀
  refine continuousAt_of_dominated (bound := B) ?_ ?_ hBint ?_
  · exact Filter.Eventually.of_forall fun q =>
      (slice_continuous g hg q).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds q₀ one_pos] with q hq
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    refine hB q (fun j => ?_) z
    have hdist : dist q q₀ < 1 := Metric.mem_ball.mp hq
    rw [dist_eq_norm] at hdist
    have h1 : ‖q‖ - ‖q₀‖ ≤ ‖q - q₀‖ := norm_sub_norm_le q q₀
    have h3 := abs_coord_le_norm q j
    linarith
  · exact ae_of_all _ fun z =>
      (hg.comp (heatPoint_diag_continuous z)).continuousAt

end Parisi.Heat.Proofs
