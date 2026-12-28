module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Filter Topology
open Local Contracts

private def clampR (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem clampR_abs_le {B x : ℝ} (hB : 0 ≤ B) : |clampR B x| ≤ B := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampR_abs_le_abs {B x : ℝ} (hB : 0 ≤ B) : |clampR B x| ≤ |x| := by
  unfold clampR
  rw [abs_le]
  have h0 : 0 ≤ |x| := abs_nonneg x
  constructor
  · exact le_max_of_le_right (le_min (by linarith) (neg_abs_le x))
  · exact max_le (by linarith) ((min_le_right B x).trans (le_abs_self x))

private theorem clampR_eq_of_abs_le {B x : ℝ} (h : |x| ≤ B) : clampR B x = x := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem continuous_clampR {X : Type} [TopologicalSpace X] (B : ℝ) {g : X → ℝ}
    (hg : Continuous g) : Continuous fun x => clampR B (g x) := by
  unfold clampR
  exact continuous_const.max (continuous_const.min hg)

section
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem continuous_sensAvg {a : Noise V} {g : Noise V → ℝ}
    (hw : ∀ σ : Spin V, Continuous fun z : Noise V => spinWeight a z σ) (hg : Continuous g) :
    Continuous (sensAvg a g) := by
  have hgauge : ∀ σ : Spin V, Continuous fun z : Noise V => gaugeNoise σ z := fun σ => by
    unfold gaugeNoise
    exact continuous_pi fun j => continuous_const.mul (continuous_apply j)
  have hsum : sensAvg a g = fun z => ∑ σ, spinWeight a z σ * g (gaugeNoise σ z) := rfl
  rw [hsum]
  exact continuous_finsetSum _ fun σ _ => (hw σ).mul (hg.comp (hgauge σ))

end

public theorem SensTruncateStep : Parisi.SensTruncateStepStatement := by
  unfold Parisi.SensTruncateStepStatement Parisi.SensTruncateStatement
  intro hB hW V _ _ a f H hf hH hbound hfint
  have hw := (hW V a).1
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + 1 := fun n => by positivity
  have hcont : ∀ n : ℕ, Continuous fun x => clampR ((n : ℝ) + 1) (f x) :=
    fun n => continuous_clampR _ hf

  have hstage1 : ∀ n : ℕ, sensObs a (fun x => clampR ((n : ℝ) + 1) (f x)) =
      ∫ z, clampR ((n : ℝ) + 1) (f z) ∂marginalGauge a := fun n =>
    hB V a (fun x => clampR ((n : ℝ) + 1) (f x)) ((n : ℝ) + 1) (by positivity)
      (hcont n).measurable (fun z => clampR_abs_le (hpos n))

  have hlimPt : ∀ x : Noise V,
      Tendsto (fun n : ℕ => clampR ((n : ℝ) + 1) (f x)) atTop (𝓝 (f x)) := by
    intro x
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdiv.eventually_ge_atTop |f x|] with n hn
    exact (clampR_eq_of_abs_le hn).symm

  have hlimAvg : ∀ z : Noise V,
      Tendsto (fun n : ℕ => sensAvg a (fun x => clampR ((n : ℝ) + 1) (f x)) z) atTop
        (𝓝 (sensAvg a f z)) := by
    intro z
    show Tendsto (fun n : ℕ => ∑ σ, spinWeight a z σ * clampR ((n : ℝ) + 1) (f (gaugeNoise σ z)))
      atTop (𝓝 (∑ σ, spinWeight a z σ * f (gaugeNoise σ z)))
    exact tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul (hlimPt (gaugeNoise σ z))

  have hsens : Tendsto (fun n : ℕ => sensObs a (fun x => clampR ((n : ℝ) + 1) (f x)))
      atTop (𝓝 (sensObs a f)) := by
    unfold sensObs
    refine tendsto_integral_of_dominated_convergence H (fun n => ?_) hH (fun n => ?_)
      (Filter.Eventually.of_forall fun z => hlimAvg z)
    · exact (continuous_sensAvg hw (hcont n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Real.norm_eq_abs]
      refine ((hW V a).2 z).2.2 (fun σ => clampR ((n : ℝ) + 1) (f (gaugeNoise σ z))) (H z)
        (fun σ => ?_)
      exact (clampR_abs_le_abs (hpos n)).trans (hbound σ z)

  have hmarg : Tendsto (fun n : ℕ => ∫ z, clampR ((n : ℝ) + 1) (f z) ∂marginalGauge a)
      atTop (𝓝 (∫ z, f z ∂marginalGauge a)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (hcont n).aestronglyMeasurable) hfint.norm (fun n => ?_)
      (Filter.Eventually.of_forall fun z => hlimPt z)
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Real.norm_eq_abs]
    exact clampR_abs_le_abs (hpos n)

  exact tendsto_nhds_unique (Tendsto.congr hstage1 hsens) hmarg

end Parisi.Sensitivity.Proofs
