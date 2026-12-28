module
public import Parisi.AuxPath.Statements.Response
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma measurable_pairSlope_left (t : ℝ) :
    Measurable (fun m : ℝ => AuxPath.pairSlope m t) := by
  unfold AuxPath.pairSlope AuxPath.pairDen
  fun_prop

private lemma hasDerivAt_integral_of_slope {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (f G : ℝ → A → ℝ) (hf : ∀ t, Integrable (f t) μ)
    (hG : ∀ t, AEStronglyMeasurable (G t) μ) (hGb : ∀ t a, ‖G t a‖ ≤ 1)
    (hd : ∀ᵐ a ∂μ, ∀ t, HasDerivAt (fun s => f s a) (G t a) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ a, f s a ∂μ) (∫ a, G t a ∂μ) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := f) (F' := G)
    (x₀ := t) (s := Set.univ) (bound := fun _ => (1 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hf s).aestronglyMeasurable) (hf t) (hG t)
    (Filter.Eventually.of_forall fun a x _ => hGb x a) (integrable_const 1)
    (hd.mono fun a ha => fun x _ => ha x)
  exact h.2

public theorem auxPathRespDom : Parisi.auxPathRespDomStatement := by
  unfold Parisi.auxPathRespDomStatement
  intro hRatio hDeriv A _ μ _ M f hM hM1 hf hlog
  have hS0 : ∀ m : ℝ, |m| ≤ 1 → AuxPath.pairSlope m 0 = m := fun m hm => (hRatio m hm).1
  have hSb : ∀ t a, ‖AuxPath.pairSlope (M a) t‖ ≤ 1 := fun t a => by
    rw [Real.norm_eq_abs]
    exact ((hRatio (M a) (hM1 a)).2 t).2.1
  have hQb : ∀ t a, ‖1 - AuxPath.pairSlope (M a) t ^ 2‖ ≤ 1 := fun t a => by
    rw [Real.norm_eq_abs]
    exact ((hRatio (M a) (hM1 a)).2 t).2.2
  have hMeasS : ∀ t, Measurable (fun a => AuxPath.pairSlope (M a) t) :=
    fun t => (measurable_pairSlope_left t).comp hM
  have hMeasQ : ∀ t, Measurable (fun a => 1 - AuxPath.pairSlope (M a) t ^ 2) :=
    fun t => measurable_const.sub ((hMeasS t).pow_const 2)
  have hIS : ∀ t, Integrable (fun a => AuxPath.pairSlope (M a) t) μ := fun t =>
    Integrable.mono' (integrable_const (1 : ℝ)) (hMeasS t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => hSb t a)
  have hd1 : ∀ᵐ a ∂μ, ∀ t, HasDerivAt (fun s => f s a) (AuxPath.pairSlope (M a) t) t := by
    filter_upwards [hlog] with a ha
    obtain ⟨c, hc, hfc⟩ := ha
    intro t
    have hfun : (fun s => f s a) = fun s => Real.log (c * AuxPath.pairDen (M a) s) :=
      funext hfc
    rw [hfun]
    exact (hDeriv hRatio (M a) (hM1 a) t).1 c hc
  have hd2 : ∀ᵐ a ∂μ, ∀ t,
      HasDerivAt (fun s => AuxPath.pairSlope (M a) s) (1 - AuxPath.pairSlope (M a) t ^ 2) t :=
    Filter.Eventually.of_forall fun a t => (hDeriv hRatio (M a) (hM1 a) t).2
  have hF : ∀ t, HasDerivAt (fun s => ∫ a, f s a ∂μ) (∫ a, AuxPath.pairSlope (M a) t ∂μ) t :=
    fun t => hasDerivAt_integral_of_slope μ f (fun t a => AuxPath.pairSlope (M a) t) hf
      (fun t => (hMeasS t).aestronglyMeasurable) hSb hd1 t
  have hG : ∀ t, HasDerivAt (fun s => ∫ a, AuxPath.pairSlope (M a) s ∂μ)
      (∫ a, (1 - AuxPath.pairSlope (M a) t ^ 2) ∂μ) t :=
    fun t => hasDerivAt_integral_of_slope μ (fun s a => AuxPath.pairSlope (M a) s)
      (fun t a => 1 - AuxPath.pairSlope (M a) t ^ 2) hIS
      (fun t => (hMeasQ t).aestronglyMeasurable) hQb hd2 t
  have hFd : deriv (fun s => ∫ a, f s a ∂μ) = fun t => ∫ a, AuxPath.pairSlope (M a) t ∂μ :=
    funext fun t => (hF t).deriv
  have hM2 : Integrable (fun a => M a ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hM.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    have h := abs_le.mp (hM1 a)
    show ‖M a ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [h.1, h.2]
  rw [hFd, (hG 0).deriv]
  have hint : ∫ a, (1 - AuxPath.pairSlope (M a) 0 ^ 2) ∂μ = ∫ a, (1 - M a ^ 2) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun a => by
      dsimp only
      rw [hS0 (M a) (hM1 a)])
  rw [hint, integral_sub (integrable_const _) hM2, integral_const]
  simp

end Parisi.AuxPath.Proofs
