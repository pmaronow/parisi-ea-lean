module
public import Parisi.Brascamp.Statements.Limit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

namespace Parisi.Brascamp.Proofs

open MeasureTheory Filter Topology

private theorem integrable_of_sq_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {h : X → ℝ}
    (hm : AEStronglyMeasurable h μ) (h2 : Integrable (fun x => h x ^ 2) μ) :
    Integrable h μ := by
  have hmaj : Integrable (fun x => (1 + h x ^ 2) / 2) μ :=
    ((integrable_const (1 : ℝ)).add h2).div_const 2
  refine Integrable.mono' hmaj hm (ae_of_all _ fun x => ?_)
  show ‖h x‖ ≤ (1 + h x ^ 2) / 2
  rw [Real.norm_eq_abs]
  have hs := sq_abs (h x)
  nlinarith [sq_nonneg (|h x| - 1), abs_nonneg (h x)]

private theorem one_div_succ_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

public theorem blVarianceLimit : Parisi.blVarianceLimitStatement := by
  unfold Parisi.blVarianceLimitStatement
  intro I _ P L f g hL hf hf2 hg hg2 hbound
  have : IsProbabilityMeasure P.toMeasure := P.2

  have hpt : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    intro x
    have h0 : Tendsto (fun n : ℕ => L * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul L)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
    show dist (g n x) (f x) ≤ L * (1 / ((n : ℝ) + 1))
    rw [Real.dist_eq]
    exact hbound n x

  have hgb : ∀ n x, |g n x| ≤ |f x| + L := by
    intro n x
    have h1 := hbound n x
    have h2 : L * (1 / ((n : ℝ) + 1)) ≤ L := by
      have he := one_div_succ_le_one n
      nlinarith [mul_nonneg hL (sub_nonneg.2 he)]
    have h3 : |g n x - f x| ≤ L := le_trans h1 h2
    have h4 := abs_sub_abs_le_abs_sub (g n x) (f x)
    linarith

  have hfm : AEStronglyMeasurable f P.toMeasure := hf.aestronglyMeasurable
  have hfI : Integrable f P.toMeasure := integrable_of_sq_integrable _ hfm hf2

  have hsq : Tendsto (fun n => ∫ x, g n x ^ 2 ∂P.toMeasure) atTop
      (𝓝 (∫ x, f x ^ 2 ∂P.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * (f x ^ 2 + L ^ 2)) ?_ ?_ ?_ ?_
    · intro n
      exact ((hg n).pow 2).aestronglyMeasurable
    · exact (hf2.add (integrable_const (L ^ 2))).const_mul 2
    · intro n
      refine ae_of_all _ fun x => ?_
      show ‖g n x ^ 2‖ ≤ 2 * (f x ^ 2 + L ^ 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb := hgb n x
      have hs1 := sq_abs (g n x)
      have hs2 := sq_abs (f x)
      nlinarith [sq_nonneg (|f x| - L),
        mul_nonneg (sub_nonneg.2 hb) (by positivity : (0 : ℝ) ≤ |f x| + L + |g n x|),
        abs_nonneg (g n x)]
    · refine ae_of_all _ fun x => ?_
      exact (hpt x).pow 2

  have hint : Tendsto (fun n => ∫ x, g n x ∂P.toMeasure) atTop
      (𝓝 (∫ x, f x ∂P.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖f x‖ + L) ?_ ?_ ?_ ?_
    · intro n
      exact (hg n).aestronglyMeasurable
    · exact hfI.norm.add (integrable_const L)
    · intro n
      refine ae_of_all _ fun x => ?_
      show ‖g n x‖ ≤ ‖f x‖ + L
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hgb n x
    · exact ae_of_all _ fun x => hpt x

  have hvar := hsq.sub (hint.pow 2)
  unfold Parisi.varOf
  exact hvar

end Parisi.Brascamp.Proofs
