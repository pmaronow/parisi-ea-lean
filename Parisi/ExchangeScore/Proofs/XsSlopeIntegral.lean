module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory Set Filter Topology

private theorem xs_hasDerivWithinAt_mean {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F G : α → ℝ → ℝ) (M : ℝ)
    (hF : ∀ y : ℝ, Integrable (fun τ => F τ y) μ)
    (hL : ∀ τ : α, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |F τ y - F τ x| ≤ M * |y - x|)
    (hC : ∀ τ : α, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F τ) (G τ θ) (Icc 0 1) θ)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => ∫ τ, F τ y ∂μ) (∫ τ, G τ θ ∂μ) (Icc 0 1) θ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]

  have key : ∀ y ∈ Icc (0:ℝ) 1 \ {θ},
      slope (fun y => ∫ τ, F τ y ∂μ) θ y = ∫ τ, (F τ y - F τ θ) / (y - θ) ∂μ := by
    intro y hy
    rw [slope_def_field, integral_div, integral_sub (hF y) (hF θ)]

  have hlim : Tendsto (fun y => ∫ τ, (F τ y - F τ θ) / (y - θ) ∂μ)
      (nhdsWithin θ (Icc 0 1 \ {θ})) (nhds (∫ τ, G τ θ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) ?_
    · exact Filter.Eventually.of_forall fun y =>
        (((hF y).sub (hF θ)).div_const (y - θ)).aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => ?_)
      refine ae_of_all _ (fun τ => ?_)
      have hne : y - θ ≠ 0 := sub_ne_zero.mpr (fun h => hy.2 (by simp [h]))
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
      exact hL τ θ hθ y hy.1
    · refine ae_of_all _ (fun τ => ?_)
      refine Tendsto.congr (fun y => slope_def_field _ _ _) ?_
      exact (hasDerivWithinAt_iff_tendsto_slope.mp (hC τ θ hθ))
  exact Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => (key y hy).symm))
    hlim

public theorem XsSlopeIntegral : Parisi.XsSlopeIntegralStatement := by
  intro d L _hμ F G M hF _hG hL hC θ hθ
  exact xs_hasDerivWithinAt_mean (Parisi.Spatial.treeLaw d L) F G M hF hL
    (fun τ θ hθ => (hC τ).2 θ hθ) θ hθ

end Parisi.ExchangeScore.Proofs
