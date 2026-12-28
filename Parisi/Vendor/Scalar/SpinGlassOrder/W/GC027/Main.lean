-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC027

open MeasureTheory Set

noncomputable section

theorem main : SpinGlass.BP.GC.InitialExpectationIntegral := by
  intro hGrid hKernel hHist V _ p hp f a hfm hfb hfc ha hab r hr
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨B, hB⟩ := hfb
  obtain ⟨Ba, hBa⟩ := hab
  set ν := SpinGlass.gridDisorderLaw p.variances.1 p.variances.2.2 with hν
  have : IsProbabilityMeasure ν := by
    rw [hν]; unfold SpinGlass.gridDisorderLaw; infer_instance

  obtain ⟨c, hc_def⟩ : ∃ c : ℝ → ℝ, ∀ s, c s = max 0 (min s 1) :=
    ⟨fun s ↦ max 0 (min s 1), fun _ ↦ rfl⟩
  have hc_mem : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s ↦ by
    rw [hc_def]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc_eq : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs ↦ by
    rw [hc_def, min_eq_left hs.2, max_eq_right hs.1]
  have hc_cont : Continuous c := by
    rw [show c = fun s ↦ max 0 (min s 1) from funext hc_def]; fun_prop

  have hΦ : Measurable (fun ω : SpinGlass.Disorder V ↦
      ((fun e ↦ ω (Sum.inl e)), SpinGlass.fieldValue ω)) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr (fun e ↦ measurable_pi_apply _)
    · exact measurable_pi_iff.mpr (fun x ↦ measurable_pi_apply _)

  have hmeasω : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω : SpinGlass.Disorder V ↦
      p.transition (fun e ↦ ω (Sum.inl e)) 0 t (SpinGlass.fieldValue ω)
        (f t (fun e ↦ ω (Sum.inl e)))) := by
    intro t ht
    have hK := ((hKernel hGrid V p hp 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht.1, ht.2⟩).1
      (f t) B (hfm t ht) (fun b y ↦ hB t ht b y)).1
    exact hK.comp hΦ

  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω : SpinGlass.Disorder V,
      |p.transition (fun e ↦ ω (Sum.inl e)) 0 s (SpinGlass.fieldValue ω)
        (f s (fun e ↦ ω (Sum.inl e)))| ≤ B := fun s hs ω ↦
    ((hKernel hGrid V p hp 0 ⟨le_rfl, zero_le_one⟩ s ⟨hs.1, hs.2⟩).1
      (f s) B (hfm s hs) (fun b y ↦ hB s hs b y)).2 _ _

  have hcont : ∀ ω : SpinGlass.Disorder V,
      Continuous (fun s ↦ p.transition (fun e ↦ ω (Sum.inl e)) 0 (c s)
        (SpinGlass.fieldValue ω) (f (c s) (fun e ↦ ω (Sum.inl e)))) := fun ω ↦
    (hfc _ _).comp_continuous hc_cont hc_mem
  obtain ⟨h, hh⟩ : ∃ h : ℝ → SpinGlass.Disorder V → ℝ, ∀ s ω,
      h s ω = p.transition (fun e ↦ ω (Sum.inl e)) 0 (c s) (SpinGlass.fieldValue ω)
        (f (c s) (fun e ↦ ω (Sum.inl e))) :=
    ⟨fun s ω ↦ p.transition (fun e ↦ ω (Sum.inl e)) 0 (c s) (SpinGlass.fieldValue ω)
      (f (c s) (fun e ↦ ω (Sum.inl e))), fun _ _ ↦ rfl⟩

  have hJ : Measurable (Function.uncurry h) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ?_) (fun s ↦ ?_)
    · simp only [hh]; exact hcont ω
    · convert hmeasω (c s) (hc_mem s) using 1
      funext ω
      exact hh s ω
  obtain ⟨H, hH⟩ : ∃ H : ℝ → SpinGlass.Disorder V → ℝ, ∀ s ω, H s ω = a (c s) * h s ω :=
    ⟨fun s ω ↦ a (c s) * h s ω, fun _ _ ↦ rfl⟩
  have hA : Measurable (fun q : ℝ × SpinGlass.Disorder V ↦ a (c q.1)) :=
    ha.comp (hc_cont.measurable.comp measurable_fst)
  have hHmeas : Measurable (Function.uncurry H) := by
    have e : Function.uncurry H = fun q : ℝ × SpinGlass.Disorder V ↦
        a (c q.1) * Function.uncurry h q := by
      funext q; exact hH q.1 q.2
    rw [e]; exact hA.mul hJ

  have hHbd : ∀ s ω, |H s ω| ≤ Ba * B := by
    intro s ω
    rw [hH, abs_mul]
    have h1 : |a (c s)| ≤ Ba := hBa (c s) (hc_mem s)
    have h2 : |h s ω| ≤ B := by rw [hh]; exact hbound (c s) (hc_mem s) ω
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  have hHs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω : SpinGlass.Disorder V,
      H s ω = a s * p.transition (fun e ↦ ω (Sum.inl e)) 0 s (SpinGlass.fieldValue ω)
        (f s (fun e ↦ ω (Sum.inl e))) := by
    intro s hs ω
    rw [hH, hh, hc_eq s hs]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (Function.uncurry H) ((volume.restrict (Ioc (0 : ℝ) r)).prod ν) := by
    refine Integrable.of_bound hHmeas.aestronglyMeasurable (Ba * B) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]; exact hHbd q.1 q.2
  have hswap := integral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) r)) (ν := ν) hint

  have hE : ∀ s ∈ Icc (0 : ℝ) 1, p.expectAt s (f s) =
      ∫ ω, p.transition (fun e ↦ ω (Sum.inl e)) 0 s (SpinGlass.fieldValue ω)
        (f s (fun e ↦ ω (Sum.inl e))) ∂ν := by
    intro s hs
    rw [hHist V p hp s hs (f s)]
    rfl
  have hEH : ∀ s ∈ Icc (0 : ℝ) 1, ∫ ω, H s ω ∂ν = a s * p.expectAt s (f s) := by
    intro s hs
    rw [hE s hs, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ hHs s hs ω)
  have hLHS : ∫ s in (0 : ℝ)..r, a s * p.expectAt s (f s) = ∫ ω, (∫ s in Ioc (0 : ℝ) r, H s ω) ∂ν := by
    rw [intervalIntegral.integral_of_le hr0, ← hswap]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ?_)
    exact (hEH s ⟨hs.1.le, hs.2.trans hr1⟩).symm
  have hRHS : SpinGlass.BP.GC.initialExpectation p
      (fun b x ↦ ∫ s in (0 : ℝ)..r, a s * p.transition b 0 s x (f s b)) =
      ∫ ω, (∫ s in Ioc (0 : ℝ) r, H s ω) ∂ν := by
    unfold SpinGlass.BP.GC.initialExpectation
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hr0]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ?_)
    exact (hHs s ⟨hs.1.le, hs.2.trans hr1⟩ ω).symm
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
    have hI : IntegrableOn (fun s ↦ ∫ ω, H s ω ∂ν) (Ioc (0 : ℝ) r) :=
      hint.integral_prod_left
    exact IntegrableOn.congr_fun hI
      (fun s hs ↦ hEH s ⟨hs.1.le, hs.2.trans hr1⟩) measurableSet_Ioc
  · rw [hLHS, hRHS]

end

end SpinGlass.W.GC027

end
