-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK023

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

open SpinGlass SpinGlass.BP.GK

instance instIsProbabilityMeasureStandardGaussianVector {V : Type} [Fintype V] :
    IsProbabilityMeasure (standardGaussianVector V) := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  unfold standardGaussianVector
  infer_instance

lemma gridHeat_add_right {V : Type} [Fintype V] (ρ : ℝ) (f : (V → ℝ) → ℝ) (x h : V → ℝ) :
    gridHeat ρ (fun w ↦ f (w + h)) x = gridHeat ρ f (x + h) := by
  unfold gridHeat
  congr 1
  funext z
  show f (fun i ↦ x i + Real.sqrt ρ * z i + h i) = f (fun i ↦ (x + h) i + Real.sqrt ρ * z i)
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

lemma heatTilt_add_right {V : Type} [Fintype V] (a ρ : ℝ) (F : (V → ℝ) → ℝ) (x h : V → ℝ) :
    heatTilt a ρ (fun w ↦ F (w + h)) x = heatTilt a ρ F (x + h) := by
  unfold heatTilt
  split_ifs
  · exact congrArg (fun t ↦ a⁻¹ * Real.log t) (gridHeat_add_right ρ (fun w ↦ Real.exp (a * F w)) x h)
  · exact gridHeat_add_right ρ F x h

lemma heatTilt_lipschitz {V : Type} [Fintype V] (hExp : GaussianExponentialMoment)
    (hContr : HeatTiltContraction) (a ρ : ℝ) (ha : 0 ≤ a) (F : (V → ℝ) → ℝ) (L : ℝ≥0)
    (hF : LipschitzWith L F) : LipschitzWith L (heatTilt a ρ F) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  set d : V → ℝ := y' - y with hd_def
  have hshift : LipschitzWith 1 (fun w : V → ℝ ↦ w + d) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_add_right]
  have hG : LipschitzWith L (fun w ↦ F (w + d)) := by
    have := hF.comp hshift
    simpa [Function.comp_def] using this
  have hdiff : ∀ w, |F w - F (w + d)| ≤ (L : ℝ) * ‖d‖ := by
    intro w
    rw [← Real.dist_eq]
    calc dist (F w) (F (w + d)) ≤ (L : ℝ) * dist w (w + d) := hF.dist_le_mul w (w + d)
      _ = (L : ℝ) * ‖d‖ := by rw [dist_eq_norm]; simp
  have key := hContr hExp V a ρ ((L : ℝ) * ‖d‖) ha (by positivity) F (fun w ↦ F (w + d))
    L L hF hG hdiff y
  rw [heatTilt_add_right] at key
  have hyd : y + d = y' := by simp [hd_def]
  rw [hyd] at key
  have hn : dist y y' = ‖d‖ := by rw [dist_eq_norm, hd_def, norm_sub_rev]
  rw [Real.dist_eq, hn]
  exact key

lemma weightedHeatLaw_def {V : Type} [Fintype V] (a ρ : ℝ) (x : V → ℝ) (c : ℝ)
    (F : (V → ℝ) → ℝ) :
    weightedHeatLaw a ρ x c F =
      ((standardGaussianVector V).map (fieldShift ρ x)).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (a * (F y - c)))) := rfl

lemma weightedHeatLaw_apply {V : Type} [Fintype V] (a ρ : ℝ) (x : V → ℝ) (c : ℝ)
    (F : (V → ℝ) → ℝ) (hF : Measurable F) {s : Set (V → ℝ)} (hs : MeasurableSet s) :
    weightedHeatLaw a ρ x c F s =
      ∫⁻ z, s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - c))))
        (fieldShift ρ x z) ∂standardGaussianVector V := by
  have hT : Measurable (fieldShift ρ x) := by
    unfold fieldShift
    fun_prop
  have hg : Measurable (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - c)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hF.sub measurable_const)))
  rw [weightedHeatLaw_def, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hg.indicator hs) hT]

lemma cancel_weight {V : Type} (a curr : ℝ) (F : (V → ℝ) → ℝ) (m : ℝ) (s : Set (V → ℝ))
    (w : V → ℝ) :
    ENNReal.ofReal (Real.exp (a * (m - curr))) *
        s.indicator (fun u ↦ ENNReal.ofReal (Real.exp (a * (F u - m)))) w =
      s.indicator (fun u ↦ ENNReal.ofReal (Real.exp (a * (F u - curr)))) w := by
  by_cases hw : w ∈ s
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    congr 2
    ring
  · simp [hw]

theorem main : SpinGlass.BP.GK.SameTiltKernelComposition := by
  intro hExp hConv hContr V _ a ρ σ ha hρ hσ F L hF x curr
  dsimp only
  set mid := heatTilt a σ F with hmid_def
  have hFm : Measurable F := hF.continuous.measurable
  have hmidL : LipschitzWith L mid := heatTilt_lipschitz hExp hContr a σ ha F L hF
  have hmidm : Measurable mid := hmidL.continuous.measurable
  have hT : Measurable (fun p : (V → ℝ) × (V → ℝ) ↦
      fieldShift σ (fieldShift ρ x p.1) p.2) := by
    unfold fieldShift
    fun_prop
  have hT2 : Measurable (fun p : (V → ℝ) × (V → ℝ) ↦ fieldShift σ p.1 p.2) := by
    unfold fieldShift
    fun_prop

  have hK : Measurable (fun y ↦ weightedHeatLaw a σ y (mid y) F) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hΦ : Measurable (fun p : (V → ℝ) × (V → ℝ) ↦
        s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - mid p.1))))
          (fieldShift σ p.1 p.2)) := by
      simp only [Set.indicator_apply]
      refine Measurable.ite (hT2 hs) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul
          ((hFm.comp hT2).sub (hmidm.comp measurable_fst))))
    have hfun : (fun y ↦ weightedHeatLaw a σ y (mid y) F s) = fun y ↦
        ∫⁻ z, s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - mid y))))
          (fieldShift σ y z) ∂standardGaussianVector V :=
      funext fun y ↦ weightedHeatLaw_apply a σ y (mid y) F hFm hs
    show Measurable (fun y ↦ weightedHeatLaw a σ y (mid y) F s)
    rw [hfun]
    exact Measurable.lintegral_prod_right' (f := fun p : (V → ℝ) × (V → ℝ) ↦
        s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - mid p.1))))
          (fieldShift σ p.1 p.2)) hΦ
  have hKs : ∀ s : Set (V → ℝ), MeasurableSet s →
      Measurable (fun y ↦ weightedHeatLaw a σ y (mid y) F s) := fun s hs =>
    (Measure.measurable_coe hs).comp hK
  have hdens : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (a * (mid y - curr)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (hmidm.sub measurable_const)))
  have hg0 : Measurable (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - curr)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (hFm.sub measurable_const)))
  have hφ : Measurable (fieldShift ρ x) := by
    unfold fieldShift
    fun_prop
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable]
  rw [weightedHeatLaw_def a ρ x curr mid]
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens (hKs s hs)]
  rw [lintegral_map ((hdens.mul (hKs s hs))) hφ]

  have hL : ∀ z : V → ℝ, ENNReal.ofReal (Real.exp (a * (mid (fieldShift ρ x z) - curr))) *
      weightedHeatLaw a σ (fieldShift ρ x z) (mid (fieldShift ρ x z)) F s =
      ∫⁻ z2, s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - curr))))
        (fieldShift σ (fieldShift ρ x z) z2) ∂standardGaussianVector V := by
    intro z
    rw [weightedHeatLaw_apply a σ _ _ F hFm hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z2 ↦ cancel_weight a curr F _ s _
  refine Eq.trans (lintegral_congr fun z ↦ hL z) ?_

  have hI : Measurable (s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (a * (F w - curr))))) :=
    hg0.indicator hs
  rw [weightedHeatLaw_def a (ρ + σ) x curr F, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← hConv V ρ σ hρ hσ x, lintegral_map hI hT, lintegral_prod]
  exact (hI.comp hT).aemeasurable

end SpinGlass.W.GK023
