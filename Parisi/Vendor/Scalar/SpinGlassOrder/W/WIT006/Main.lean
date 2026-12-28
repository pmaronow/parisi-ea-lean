-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SKMB.Targets.ParisiMassLocal

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.WIT006

open MeasureTheory ProbabilityTheory Filter Topology Set
open SpinGlass.BP.WIT

noncomputable section

theorem terminal_hasDerivAt (x : ℝ) : HasDerivAt terminal (Real.tanh x) x := by
  unfold terminal
  have h := ((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem terminal_continuous : Continuous terminal :=
  continuous_iff_continuousAt.2 fun x => (terminal_hasDerivAt x).continuousAt

theorem terminal_measurable : Measurable terminal := terminal_continuous.measurable

theorem terminal_lip : ∀ x y : ℝ, |terminal x - terminal y| ≤ |x - y| := by
  intro x y
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := terminal) (s := univ) (C := 1)
    (fun z _ => (terminal_hasDerivAt z).differentiableAt)
    (fun z _ => by
      rw [(terminal_hasDerivAt z).deriv, Real.norm_eq_abs]
      exact (Real.abs_tanh_lt_one z).le)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem terminal_hasLinearGrowth : SKMB.SpinGlass.HasLinearGrowth terminal := by
  refine ⟨|terminal 0|, 1, abs_nonneg _, zero_le_one, fun y => ?_⟩
  have h := terminal_lip y 0
  rw [sub_zero] at h
  have h2 := abs_add_le (terminal y - terminal 0) (terminal 0)
  rw [sub_add_cancel] at h2
  linarith

theorem tilt_eq_parisiStep {d : ℝ} (hd : 0 ≤ d) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    scalarGaussianTilt a (Real.toNNReal d) terminal y =
      SKMB.SpinGlass.Targets.parisiStep a d terminal y := by
  rw [scalarGaussianTilt_eq_standardNormal _ _ terminal_measurable y]
  have ha' : a ≠ 0 := ha.ne'
  simp only [SKMB.SpinGlass.Targets.parisiStep, ha, ha', ite_true, ite_false, Real.coe_toNNReal d hd,
    standardNormal, one_div]

theorem parisi_mass_bound {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ y m : ℝ, m ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      |deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal y) m| ≤ C :=
  ⟨_, fun y m hm => SKMB.SpinGlass.Targets.abs_deriv_parisiStep_mass_le
    terminal_hasLinearGrowth terminal_measurable terminal_lip (by norm_num) hm hd y⟩

theorem heat_tilt_hasDerivAt (hT : TiltOneMassDerivative) {d v : ℝ} (hd : 0 < d) :
    HasDerivAt
      (fun θ : ℝ => scalarGaussianHeat (scalarGaussianTilt (1 - θ) (Real.toNNReal d) terminal) v 0)
      (-(rightTiltResponse v d)) 0 := by
  have hdn : 0 ≤ d := hd.le
  obtain ⟨C, hC⟩ := parisi_mass_bound hd
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  have hA := terminal_hasLinearGrowth
  have hmeas := terminal_measurable
  have hbridge : ∀ a : ℝ, 0 < a → ∀ y : ℝ,
      scalarGaussianTilt a (Real.toNNReal d) terminal y =
        SKMB.SpinGlass.Targets.parisiStep a d terminal y :=
    fun a ha y => tilt_eq_parisiStep hdn ha y

  have hQ : ∀ y : ℝ, deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal y) 1 =
      Paper.doobOperator (Real.toNNReal d) terminal y - terminal y - d / 2 := by
    intro y
    have hT' := hT d hd y
    refine (hT'.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds zero_lt_one] with a ha
    exact (hbridge a ha y).symm
  have hDmeas : Measurable (fun y => deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal y) 1) :=
    SKMB.SpinGlass.Targets.measurable_deriv_parisiStep_mass hA hmeas 1 d
  have hDbdd : ∀ y : ℝ, |deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal y) 1| ≤ C :=
    fun y => hC y 1 ⟨by norm_num, by norm_num⟩
  have hDint : Integrable
      (fun z : ℝ => deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1)
      standardNormal := by
    refine Integrable.of_bound ((hDmeas.comp (by fun_prop :
      Measurable fun z : ℝ => 0 + Real.sqrt v * z)).aestronglyMeasurable) C
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hDbdd _
  have hTermInt : Integrable (fun z : ℝ => terminal (0 + Real.sqrt v * z)) standardNormal :=
    SKMB.SpinGlass.integrable_of_hasLinearGrowth hA hmeas 0 v
  have hDoobInt : Integrable
      (fun z : ℝ => Paper.doobOperator (Real.toNNReal d) terminal (0 + Real.sqrt v * z))
      standardNormal := by
    have hsum : Integrable
        (fun z : ℝ => deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1
          + terminal (0 + Real.sqrt v * z) + d / 2) standardNormal :=
      (hDint.add hTermInt).add (integrable_const (d / 2))
    refine hsum.congr (ae_of_all _ fun z => ?_)
    simp only [hQ]
    ring
  have hint : Integrable
      (fun z : ℝ => SKMB.SpinGlass.Targets.parisiStep (1 - 0) d terminal (0 + Real.sqrt v * z))
      standardNormal := by
    rw [sub_zero]
    exact SKMB.SpinGlass.integrable_of_hasLinearGrowth
      (SKMB.SpinGlass.Targets.hasLinearGrowth_parisiStep hA hmeas 1 d)
      (SKMB.SpinGlass.Targets.measurable_parisiStep hmeas 1 d) 0 v
  have hs : Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hb : ∀ᵐ z ∂standardNormal, ∀ u ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4),
      |SKMB.SpinGlass.Targets.parisiStep (1 - u) d terminal (0 + Real.sqrt v * z) -
          SKMB.SpinGlass.Targets.parisiStep (1 - 0) d terminal (0 + Real.sqrt v * z)|
        ≤ C * |u - 0| := by
    refine ae_of_all _ fun z u hu => ?_
    have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun m => SKMB.SpinGlass.Targets.parisiStep m d terminal (0 + Real.sqrt v * z))
      (s := Icc (1 / 2 : ℝ) (3 / 2))
      (fun m _ => SKMB.SpinGlass.Targets.differentiable_parisiStep_mass hA hmeas d _ m)
      (fun m hm => by rw [Real.norm_eq_abs]; exact hC _ m hm)
      (convex_Icc _ _)
      (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) from ⟨by norm_num, by norm_num⟩)
      (show (1 - u) ∈ Icc (1 / 2 : ℝ) (3 / 2) from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    have h2 : ‖SKMB.SpinGlass.Targets.parisiStep (1 - u) d terminal (0 + Real.sqrt v * z) -
        SKMB.SpinGlass.Targets.parisiStep 1 d terminal (0 + Real.sqrt v * z)‖ ≤ C * |u| := by
      simpa only [show (1 - u) - 1 = -u by ring, norm_neg, Real.norm_eq_abs] using hMV
    rw [Real.norm_eq_abs] at h2
    simpa only [sub_zero] using h2
  have hdz : ∀ᵐ z ∂standardNormal, HasDerivAt
      (fun u => SKMB.SpinGlass.Targets.parisiStep (1 - u) d terminal (0 + Real.sqrt v * z))
      (-(deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1)) 0 := by
    refine ae_of_all _ fun z => ?_
    have h1 : HasDerivAt (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z))
        (deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1) (1 - 0) := by
      rw [sub_zero]
      exact (SKMB.SpinGlass.Targets.differentiable_parisiStep_mass hA hmeas d _ 1).hasDerivAt
    exact h1.comp_const_sub 1 0
  have hH := SKMB.SpinGlass.Targets.hasDerivAt_integral_of_anchored_bound (μ := standardNormal)
    (t := 0) (s := Ioo (-(1 / 4 : ℝ)) (1 / 4))
    (F := fun u z => SKMB.SpinGlass.Targets.parisiStep (1 - u) d terminal (0 + Real.sqrt v * z))
    (D := fun z => -(deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1))
    (bound := fun _ => C) hs
    (fun u _ => ((SKMB.SpinGlass.Targets.measurable_parisiStep hmeas (1 - u) d).comp
      (by fun_prop : Measurable fun z : ℝ => 0 + Real.sqrt v * z)).aestronglyMeasurable)
    hint
    ((hDmeas.comp (by fun_prop : Measurable fun z : ℝ => 0 + Real.sqrt v * z)).neg.aestronglyMeasurable)
    hb (integrable_const C) hdz

  have hval : ∫ z, -(deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1)
      ∂standardNormal = -(rightTiltResponse v d) := by
    rw [integral_neg]
    congr 1
    have hcongr : (fun z : ℝ => deriv (fun a => SKMB.SpinGlass.Targets.parisiStep a d terminal (0 + Real.sqrt v * z)) 1)
        = fun z : ℝ => Paper.doobOperator (Real.toNNReal d) terminal (0 + Real.sqrt v * z)
          - terminal (0 + Real.sqrt v * z) - d / 2 := funext fun z => hQ _
    have hsub1 : Integrable
        (fun z : ℝ => Paper.doobOperator (Real.toNNReal d) terminal (0 + Real.sqrt v * z)
          - terminal (0 + Real.sqrt v * z)) standardNormal := hDoobInt.sub hTermInt
    rw [hcongr, integral_sub hsub1 (integrable_const _), integral_sub hDoobInt hTermInt,
      integral_const]
    unfold rightTiltResponse averagedDoob scalarGaussianHeat
    simp
  have hEq : (fun u => scalarGaussianHeat (scalarGaussianTilt (1 - u) (Real.toNNReal d) terminal) v 0)
      =ᶠ[𝓝 (0 : ℝ)] (fun u => ∫ z, SKMB.SpinGlass.Targets.parisiStep (1 - u) d terminal
        (0 + Real.sqrt v * z) ∂standardNormal) := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 4 : ℝ)) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    unfold scalarGaussianHeat
    congr 1
    funext z
    exact hbridge (1 - u) (by linarith [hu.2]) _
  rw [← hval]
  exact hH.congr_of_eventuallyEq hEq

theorem main : SpinGlass.BP.WIT.RightTrialMassDerivative := by
  unfold SpinGlass.BP.WIT.RightTrialMassDerivative
  intro hT t γ ht _hγ q r hqr
  have hd : 0 < t * ((r : ℝ) - (q : ℝ)) := mul_pos ht (sub_pos.2 hqr)
  have hA := heat_tilt_hasDerivAt hT (v := γ + t * (q : ℝ)) hd
  have h1 : HasDerivAt (fun θ : ℝ => θ * ((r : ℝ) ^ 2 - (q : ℝ) ^ 2))
      ((r : ℝ) ^ 2 - (q : ℝ) ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((r : ℝ) ^ 2 - (q : ℝ) ^ 2)
  have hP : HasDerivAt
      (fun θ : ℝ => t * (1 - (r : ℝ)) / 2 - t / 4 * (1 - ((1 - θ) * (q : ℝ) ^ 2 + θ * (r : ℝ) ^ 2)))
      (t / 4 * ((r : ℝ) ^ 2 - (q : ℝ) ^ 2)) 0 := by
    have hfun : (fun θ : ℝ => t * (1 - (r : ℝ)) / 2 - t / 4 * (1 - ((1 - θ) * (q : ℝ) ^ 2 + θ * (r : ℝ) ^ 2)))
        = fun θ : ℝ => (t * (1 - (r : ℝ)) / 2 - t / 4 * (1 - (q : ℝ) ^ 2)) +
            t / 4 * (θ * ((r : ℝ) ^ 2 - (q : ℝ) ^ 2)) := by
      funext θ
      ring
    rw [hfun]
    exact (h1.const_mul (t / 4)).const_add _
  have hfunEq : rightTrial t γ q r = fun θ : ℝ =>
      scalarGaussianHeat (scalarGaussianTilt (1 - θ) (Real.toNNReal (t * ((r : ℝ) - (q : ℝ)))) terminal)
        (γ + t * (q : ℝ)) 0 +
      (t * (1 - (r : ℝ)) / 2 - t / 4 * (1 - ((1 - θ) * (q : ℝ) ^ 2 + θ * (r : ℝ) ^ 2))) := by
    funext θ
    unfold rightTrial
    ring
  rw [hfunEq]
  exact ((hA.add hP).congr_deriv (by ring)).hasDerivWithinAt

end
end SpinGlass.W.WIT006
