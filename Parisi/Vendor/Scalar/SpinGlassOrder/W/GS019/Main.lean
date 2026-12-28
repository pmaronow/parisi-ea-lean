-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS019

open MeasureTheory Set
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped Classical

noncomputable section

private lemma mix_eq_of_mem {ν η : OrderParameter} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((mix ν η θ : OrderParameter) : Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • (ν : Measure (Icc (0 : ℝ) 1)) +
        ENNReal.ofReal θ • (η : Measure (Icc (0 : ℝ) 1)) := by
  simp [mix, hθ]

private lemma mix_mix_eq {ν η : OrderParameter} {θ s : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    mix (mix ν η θ) η s = mix ν η (θ + (1 - θ) * s) := by
  have ht : θ + (1 - θ) * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hθ.1, hθ.2, hs.1, hs.2], by nlinarith [hθ.1, hθ.2, hs.1, hs.2]⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [mix_eq_of_mem hs, mix_eq_of_mem hθ, mix_eq_of_mem ht]
  have e1 : ENNReal.ofReal (1 - s) * ENNReal.ofReal (1 - θ) =
      ENNReal.ofReal (1 - (θ + (1 - θ) * s)) := by
    rw [← ENNReal.ofReal_mul (by linarith [hs.2])]
    congr 1
    ring
  have e2 : ENNReal.ofReal (1 - s) * ENNReal.ofReal θ + ENNReal.ofReal s =
      ENNReal.ofReal (θ + (1 - θ) * s) := by
    rw [← ENNReal.ofReal_mul (by linarith [hs.2]),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hs.2]) hθ.1) hs.1]
    congr 1
    ring
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, e2, e1]

private lemma mix_eq_mix_symm {ν η : OrderParameter} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    mix ν η θ = mix η ν (1 - θ) := by
  have h1 : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [mix_eq_of_mem hθ, mix_eq_of_mem h1, sub_sub_cancel]
  exact add_comm _ _

private lemma cumulative_monotone (μ : OrderParameter) : Monotone (cumulative μ) := by
  intro a b hab
  unfold cumulative
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => le_trans hx hab)

private lemma valid_mk {V : Type} [Fintype V] {v : Variances V} {μ : OrderParameter}
    {levels : List ℝ} (h1 : 1 ≤ Fintype.card V) (hv : v.Feasible)
    (hμ : IsTrialGrid μ levels) : (Trial.mk v μ levels).Valid := by
  unfold Trial.Valid
  exact ⟨h1, hv, hμ⟩

private lemma meanOverlap_mem_Icc {V : Type} [Fintype V] {p : Trial V}
    (hCov : GridCovariance) (hKernel : GridKernel) (hp : p.Valid) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : p.meanOverlap r ∈ Icc (0 : ℝ) 1 :=
  ((hCov hKernel V p hp).2.1 r hr).2

private theorem mixture_derivative {V : Type} [Fintype V] {p : Trial V}
    (hMix : GridMixture)
    (hVar : ∀ p' : Trial V, p'.Valid → p'.variances = p.variances → p'.levels = p.levels →
      ∀ η : OrderParameter, IsTrialGrid η p.levels → HasTrialEnergyVariation p' η)
    (hp : p.Valid) {α β : OrderParameter} (hα : IsTrialGrid α p.levels)
    (hβ : IsTrialGrid β p.levels) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ (Trial.mk p.variances (mix α β s) p.levels).energy)
      (p.variances.2.1 / 2 * ∫ r in (0 : ℝ)..1,
        (cumulative β r - cumulative α r) *
          ((Trial.mk p.variances (mix α β t) p.levels).meanOverlap r - r))
      (Icc t 1) t := by
  have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  obtain ⟨hmixT, hcumT⟩ := (hMix α β p.levels hα hβ).2.2 t htI
  have hqValid : (Trial.mk p.variances (mix α β t) p.levels).Valid :=
    valid_mk hp.1 hp.2.1 hmixT
  have hTEV := hVar (Trial.mk p.variances (mix α β t) p.levels) hqValid rfl rfl β hβ
  unfold HasTrialEnergyVariation at hTEV
  obtain ⟨-, hE, -⟩ := hTEV
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hψd : HasDerivWithinAt (fun x : ℝ ↦ (x - t) / (1 - t)) (1 / (1 - t)) (Icc t 1) t :=
    (((hasDerivAt_id' t).sub_const t).div_const (1 - t)).hasDerivWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ (x - t) / (1 - t)) (Icc t 1) (Icc (0 : ℝ) 1) := by
    intro x hx
    refine ⟨div_nonneg (by linarith [hx.1]) h1t.le, ?_⟩
    rw [div_le_one h1t]
    linarith [hx.2]
  have hcomp := HasDerivWithinAt.scomp t
    (by simp only [sub_self, zero_div]; exact hE) hψd hmaps
  have hkey : ∀ y ∈ Icc t 1,
      (fun s ↦ (mixtureTrial (Trial.mk p.variances (mix α β t) p.levels) β s).energy)
        ((y - t) / (1 - t)) = (Trial.mk p.variances (mix α β y) p.levels).energy := by
    intro y hy
    have hψmem : (y - t) / (1 - t) ∈ Icc (0 : ℝ) 1 := hmaps hy
    have hid : t + (1 - t) * ((y - t) / (1 - t)) = y := by
      field_simp
      ring
    show (Trial.mk p.variances (mix (mix α β t) β ((y - t) / (1 - t))) p.levels).energy = _
    rw [mix_mix_eq htI hψmem, hid]
  have hint : ∫ r in (0 : ℝ)..1,
      (cumulative β r - cumulative (mix α β t) r) *
        ((Trial.mk p.variances (mix α β t) p.levels).meanOverlap r - r) =
      (1 - t) * ∫ r in (0 : ℝ)..1,
        (cumulative β r - cumulative α r) *
          ((Trial.mk p.variances (mix α β t) p.levels).meanOverlap r - r) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    rw [hcumT r]
    ring
  have hfinal := hcomp.congr (fun y hy ↦ (hkey y hy).symm) ((hkey t ⟨le_rfl, by linarith [ht.2]⟩).symm)
  convert hfinal using 1
  dsimp only
  rw [hint, smul_eq_mul]
  field_simp

theorem main : SpinGlass.BP.GS.EnergyMixtureBound := by
  unfold SpinGlass.BP.GS.EnergyMixtureBound
  intro hKernel hCov hMix V _ p hp hVar η hη
  have hν : IsTrialGrid p.law p.levels := hp.2.2
  have hc0 : 0 ≤ p.variances.2.1 := hp.2.1.2.1
  have hMixGrid : ∀ x ∈ Icc (0 : ℝ) 1, IsTrialGrid (mix p.law η x) p.levels :=
    fun x hx => ((hMix p.law η p.levels hν hη).2.2 x hx).1
  have hMeanMix : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      (Trial.mk p.variances (mix p.law η x) p.levels).meanOverlap r ∈ Icc (0 : ℝ) 1 :=
    fun x hx r hr => meanOverlap_mem_Icc hCov hKernel
      (valid_mk hp.1 hp.2.1 (hMixGrid x hx)) hr
  have hInt : IntervalIntegrable (fun r ↦ |cumulative η r - cumulative p.law r|) volume 0 1 :=
    ((cumulative_monotone η).intervalIntegrable.sub
      (cumulative_monotone p.law).intervalIntegrable).abs

  have hRight : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ (Trial.mk p.variances (mix p.law η s) p.levels).energy)
        (p.variances.2.1 / 2 * ∫ r in (0 : ℝ)..1,
          (cumulative η r - cumulative p.law r) *
            ((Trial.mk p.variances (mix p.law η t) p.levels).meanOverlap r - r))
        (Icc t 1) t :=
    fun t ht => mixture_derivative hMix hVar hp hν hη ht

  have hCont : ContinuousOn
      (fun x ↦ (Trial.mk p.variances (mix p.law η x) p.levels).energy) (Icc 0 1) := by
    intro θ hθ
    rw [← Icc_union_Icc_eq_Icc hθ.1 hθ.2]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h0 : θ = 0
      · subst h0
        simp only [Icc_self]
        exact continuousWithinAt_singleton
      · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
        have ht' : 1 - θ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith⟩
        have hG := (mixture_derivative hMix hVar hp hη hν ht').continuousWithinAt
        have hcomp := hG.comp (f := fun x : ℝ ↦ 1 - x) (s := Icc 0 θ) (t := Icc (1 - θ) 1)
          (x := θ) (continuous_const.sub continuous_id).continuousWithinAt
          (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        refine hcomp.congr (fun x hx ↦ ?_) ?_
        · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, hθ.2]⟩
          simp only [Function.comp]
          rw [mix_eq_mix_symm hxI]
        · have hθI : θ ∈ Icc (0 : ℝ) 1 := hθ
          simp only [Function.comp]
          rw [mix_eq_mix_symm hθI]
    · by_cases h1 : θ = 1
      · subst h1
        simp only [Icc_self]
        exact continuousWithinAt_singleton
      · have hlt : θ < 1 := lt_of_le_of_ne hθ.2 h1
        exact (hRight θ ⟨hθ.1, hlt⟩).continuousWithinAt

  have hBound : ∀ x ∈ Ico (0 : ℝ) 1,
      ‖p.variances.2.1 / 2 * ∫ r in (0 : ℝ)..1,
          (cumulative η r - cumulative p.law r) *
            ((Trial.mk p.variances (mix p.law η x) p.levels).meanOverlap r - r)‖ ≤
        p.variances.2.1 / 2 * ∫ r in (0 : ℝ)..1, |cumulative η r - cumulative p.law r| := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hpt : ∀ r ∈ Ioc (0 : ℝ) 1,
        ‖(cumulative η r - cumulative p.law r) *
            ((Trial.mk p.variances (mix p.law η x) p.levels).meanOverlap r - r)‖ ≤
          |cumulative η r - cumulative p.law r| := by
      intro r hr
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
      have hM := hMeanMix x hx' r hr'
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hM.1, hM.2, hr'.1, hr'.2]
    have hI := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hpt) hInt
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg hc0 zero_le_two)]
    exact mul_le_mul_of_nonneg_left hI (div_nonneg hc0 zero_le_two)
  have hIci : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ (Trial.mk p.variances (mix p.law η s) p.levels).energy)
        (p.variances.2.1 / 2 * ∫ r in (0 : ℝ)..1,
          (cumulative η r - cumulative p.law r) *
            ((Trial.mk p.variances (mix p.law η x) p.levels).meanOverlap r - r))
        (Ici x) x :=
    fun x hx => (hRight x hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hx.2)
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment hCont hIci hBound 1
    ⟨zero_le_one, le_rfl⟩
  have e1 : (Trial.mk p.variances (mix p.law η 1) p.levels).energy =
      (Trial.mk p.variances η p.levels).energy := by
    rw [(hMix p.law η p.levels hν hη).2.1]
  have e0 : (Trial.mk p.variances (mix p.law η 0) p.levels).energy = p.energy := by
    rw [(hMix p.law η p.levels hν hη).1]
  rw [e1, e0, Real.norm_eq_abs, sub_zero, mul_one] at hseg
  exact hseg

end

end SpinGlass.W.GS019
