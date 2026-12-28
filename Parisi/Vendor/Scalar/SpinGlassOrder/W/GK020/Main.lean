-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK020

open SpinGlass SpinGlass.BP.GK SpinGlass.BP.GRID0 MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

section Analysis

variable {V : Type} [Fintype V]

instance standardGaussianVector_isProbability :
    IsProbabilityMeasure (standardGaussianVector V) := by
  unfold standardGaussianVector standardNormal
  infer_instance

theorem abs_sub_le_of_lipschitz {K : ℝ≥0} {F : (Bond V → ℝ) × (V → ℝ) → ℝ}
    (hF : LipschitzWith K F) (b : Bond V → ℝ) (x y : V → ℝ) :
    |F (b, y) - F (b, x)| ≤ K * dist y x := by
  have h := hF.dist_le_mul (b, y) (b, x)
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq] at h
  exact h

theorem dist_shift_le {σ : ℝ} (hσ : 0 ≤ σ) (x z : V → ℝ) :
    dist (fun i ↦ x i + σ * z i) x ≤ σ * ‖z‖ := by
  refine (dist_pi_le_iff (mul_nonneg hσ (norm_nonneg z))).2 fun i ↦ ?_
  rw [dist_eq_norm]
  simp only [add_sub_cancel_left, norm_mul, Real.norm_eq_abs, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm z i) hσ

theorem integrable_exp_shift (hExp : GaussianExponentialMoment) {K : ℝ≥0}
    {F : (Bond V → ℝ) × (V → ℝ) → ℝ} (hF : LipschitzWith K F)
    (b : Bond V → ℝ) (x : V → ℝ) {a σ c0 : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) :
    Integrable (fun z : V → ℝ ↦ Real.exp (a * (F (b, fun i ↦ x i + σ * z i) - c0)))
      (standardGaussianVector V) := by
  have hcont : Continuous (fun z : V → ℝ ↦ Real.exp (a * (F (b, fun i ↦ x i + σ * z i) - c0))) := by
    have hs : Continuous (fun z : V → ℝ ↦ (b, fun i ↦ x i + σ * z i)) := by
      exact continuous_const.prodMk (by fun_prop)
    exact Real.continuous_exp.comp (continuous_const.mul ((hF.continuous.comp hs).sub continuous_const))
  refine Integrable.mono' (((hExp V (a * K * σ)).const_mul (Real.exp (a * (F (b, x) - c0)))))
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have hd := abs_sub_le_of_lipschitz hF b x (fun i ↦ x i + σ * z i)
  have hdist := dist_shift_le (V := V) hσ x z
  have hlip : |F (b, fun i ↦ x i + σ * z i) - F (b, x)| ≤ K * (σ * ‖z‖) :=
    hd.trans (mul_le_mul_of_nonneg_left hdist K.2)
  have hexp : a * (F (b, fun i ↦ x i + σ * z i) - c0) ≤
      a * (F (b, x) - c0) + a * K * σ * ‖z‖ := by
    have h1 : F (b, fun i ↦ x i + σ * z i) - F (b, x) ≤ K * (σ * ‖z‖) :=
      (le_abs_self _).trans hlip
    have h2 : a * (F (b, fun i ↦ x i + σ * z i) - c0) - a * (F (b, x) - c0) ≤
        a * (K * (σ * ‖z‖)) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) ha
    nlinarith [h2]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (a * (F (b, fun i ↦ x i + σ * z i) - c0))
      ≤ Real.exp (a * (F (b, x) - c0) + a * K * σ * ‖z‖) := Real.exp_le_exp.2 hexp
    _ = Real.exp (a * (F (b, x) - c0)) * Real.exp (a * K * σ * ‖z‖) := Real.exp_add _ _
    _ = Real.exp (a * (F (b, x) - c0)) * Real.exp (a * K * σ * ‖z‖) := rfl

end Analysis

section Density

variable {V : Type}

theorem integral_density_map (γ : Measure (V → ℝ)) (T : (V → ℝ) → (V → ℝ)) (hT : Measurable T)
    (g : (V → ℝ) → ℝ) (hg : Measurable g) (f : (V → ℝ) → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂((γ.map T).withDensity fun y ↦ ENNReal.ofReal (Real.exp (g y))) =
      ∫ z, Real.exp (g (T z)) * f (T z) ∂γ := by
  have hw : Measurable fun y ↦ ENNReal.ofReal (Real.exp (g y)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [integral_map hT.aemeasurable]
  · congr 1
    funext z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  · exact ((ENNReal.measurable_toReal.comp hw).smul hf).aestronglyMeasurable

end Density

section Kernel

variable {V : Type} [Fintype V]

theorem tiltedCore (hExp : GaussianExponentialMoment) {K : ℝ≥0}
    {N M : (Bond V → ℝ) × (V → ℝ) → ℝ} (hN : LipschitzWith K N) (hM : Continuous M)
    (a ρ : ℝ) (ha : 0 ≤ a)
    (hMform : ∀ b x, 0 < a → M (b, x) = a⁻¹ * Real.log
      (∫ z, Real.exp (a * N (b, fun i ↦ x i + Real.sqrt ρ * z i)) ∂standardGaussianVector V)) :
    IsFieldKernel
      (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
        ((standardGaussianVector V).map (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx)))))
      (fun bx f ↦ gridHeat ρ (fun y ↦ Real.exp (a * (N (bx.1, y) - M bx)) * f y) bx.2) := by
  have hT : Continuous (fun p : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦
      fun i ↦ p.1.2 i + Real.sqrt ρ * p.2 i) := by fun_prop
  have hNc : Continuous (fun p : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦
      N (p.1.1, fun i ↦ p.1.2 i + Real.sqrt ρ * p.2 i)) :=
    hN.continuous.comp (continuous_fst.comp continuous_fst |>.prodMk hT)

  have hwm : ∀ bx : (Bond V → ℝ) × (V → ℝ),
      Measurable (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx)))) := by
    intro bx
    have hy : Continuous (fun y : V → ℝ ↦ N (bx.1, y)) :=
      hN.continuous.comp (continuous_const.prodMk continuous_id)
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (hy.sub continuous_const))).measurable
  have key : ∀ (bx : (Bond V → ℝ) × (V → ℝ)) (f : (V → ℝ) → ℝ), Measurable f →
      ∫ y, f y ∂(((standardGaussianVector V).map (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx))))) =
        ∫ z, Real.exp (a * (N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * z i) - M bx)) *
          f (fun i ↦ bx.2 i + Real.sqrt ρ * z i) ∂standardGaussianVector V := by
    intro bx f hf
    have hg : Measurable (fun y ↦ a * (N (bx.1, y) - M bx)) := by
      have hy : Continuous (fun y : V → ℝ ↦ N (bx.1, y)) :=
        hN.continuous.comp (continuous_const.prodMk continuous_id)
      exact (continuous_const.mul (hy.sub continuous_const)).measurable
    have hTm : Measurable (fun z : V → ℝ ↦ fun i ↦ bx.2 i + Real.sqrt ρ * z i) :=
      (continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))).measurable
    exact integral_density_map _ _ hTm _ hg f hf
  have hmass : ∀ bx : (Bond V → ℝ) × (V → ℝ),
      ∫ z, Real.exp (a * (N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * z i) - M bx))
        ∂standardGaussianVector V = 1 := by
    intro bx
    rcases ha.eq_or_lt with ha0 | hapos
    · rw [← ha0]
      simp
    · have hint0 := integrable_exp_shift hExp hN bx.1 bx.2 (c0 := 0) ha (Real.sqrt_nonneg ρ)
      simp only [sub_zero] at hint0
      have hGpos : 0 < ∫ w, Real.exp (a * N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * w i))
          ∂standardGaussianVector V :=
        integral_exp_pos (f := fun w : V → ℝ ↦ a * N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * w i)) hint0
      have hcurr : Real.exp (a * M bx) =
          ∫ w, Real.exp (a * N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * w i))
            ∂standardGaussianVector V := by
        rw [hMform bx.1 bx.2 hapos, mul_inv_cancel_left₀ hapos.ne']
        exact Real.exp_log hGpos
      have hfun : ∀ z : V → ℝ,
          Real.exp (a * (N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * z i) - M bx)) =
            Real.exp (a * N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * z i)) /
              ∫ w, Real.exp (a * N (bx.1, fun i ↦ bx.2 i + Real.sqrt ρ * w i))
                ∂standardGaussianVector V := by
        intro z
        rw [← hcurr, mul_sub, Real.exp_sub]
      simp only [hfun]
      rw [integral_div]
      exact div_self hGpos.ne'
  have hprob : ∀ bx : (Bond V → ℝ) × (V → ℝ),
      IsProbabilityMeasure (((standardGaussianVector V).map
        (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx))))) := by
    intro bx
    refine isProbabilityMeasure_iff.2 ?_
    have h1 : ∫ _, (1 : ℝ) ∂(((standardGaussianVector V).map
        (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx)))))  = 1 := by
      rw [key bx (fun _ ↦ 1) measurable_const]
      simp only [mul_one]
      exact hmass bx
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff _).1 h1
  have hK : Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
      ((standardGaussianVector V).map (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx))))) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    let Φ : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) → ENNReal := fun p ↦
      S.indicator (fun _ ↦ (1 : ENNReal))
        (fun i ↦ p.1.2 i + Real.sqrt ρ * p.2 i) *
        ENNReal.ofReal (Real.exp (a * (N (p.1.1, fun i ↦ p.1.2 i + Real.sqrt ρ * p.2 i) - M p.1)))
    have hΦ : Measurable Φ := by
      refine Measurable.mul ?_ ?_
      · exact (measurable_const.indicator hS).comp hT.measurable
      · exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (hNc.sub (hM.comp continuous_fst)))).measurable
    have heq : ∀ bx : (Bond V → ℝ) × (V → ℝ),
        ((standardGaussianVector V).map (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx)))) S =
          ∫⁻ z, Φ (bx, z) ∂standardGaussianVector V := by
      intro bx
      have hTm : Measurable (fun z : V → ℝ ↦ fun i ↦ bx.2 i + Real.sqrt ρ * z i) :=
        (continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))).measurable
      rw [withDensity_apply _ hS, ← lintegral_indicator hS,
        lintegral_map ((hwm bx).indicator hS) hTm]
      refine lintegral_congr fun z ↦ ?_
      by_cases h : (fun i ↦ bx.2 i + Real.sqrt ρ * z i) ∈ S <;> simp [Φ, Set.indicator, h]
    have hfun : (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
        ((standardGaussianVector V).map (fun z i ↦ bx.2 i + Real.sqrt ρ * z i)).withDensity
          (fun y ↦ ENNReal.ofReal (Real.exp (a * (N (bx.1, y) - M bx)))) S) =
        fun bx ↦ ∫⁻ z, Φ (bx, z) ∂standardGaussianVector V := funext heq
    rw [hfun]
    exact Measurable.lintegral_prod_right' hΦ
  refine ⟨hK, fun bx ↦ ⟨hprob bx, ?_⟩⟩
  rintro f hf ⟨C, hC⟩
  have := hprob bx
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun y ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    exact hC y
  · exact (key bx f hf).symm

end Kernel

theorem main : SpinGlass.BP.GK.TiltedStepKernel := by
  intro hExp hLip V _ c ν q r tail
  obtain ⟨K, hN⟩ : ∃ K : ℝ≥0, LipschitzWith K
      (fun w : (Bond V → ℝ) × (V → ℝ) ↦ finiteGridValue w.1 c ν (r :: tail) w.2) :=
    ⟨_, (hLip V c ν (r :: tail)).1⟩
  have hM : Continuous
      (fun w : (Bond V → ℝ) × (V → ℝ) ↦ finiteGridValue w.1 c ν (q :: r :: tail) w.2) :=
    (hLip V c ν (q :: r :: tail)).1.continuous
  exact tiltedCore hExp hN hM (cumulative ν q) (c * (r - q)) ENNReal.toReal_nonneg
    (fun b x hpos ↦ by
      rw [finiteGridValue]
      simp only [hpos, ↓reduceIte]
      rfl)

end

end SpinGlass.W.GK020

end
