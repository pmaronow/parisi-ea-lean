-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC003

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem abs_integral_le_of_prob {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] {g : β → ℝ} {B : ℝ} (h : ∀ y, |g y| ≤ B) :
    |∫ y, g y ∂μ| ≤ B := by
  have h1 : ‖∫ y, g y ∂μ‖ ≤ B * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (fun y ↦ by
      rw [Real.norm_eq_abs]; exact h y))
  simpa [Real.norm_eq_abs, probReal_univ] using h1

theorem measurable_integral_of_measurable_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : α → Measure β) (hμ : Measurable μ) {g : β → ℝ}
    (hg : Measurable g) : Measurable fun a ↦ ∫ y, g y ∂μ a := by
  let κ : Kernel α β := ⟨μ, hμ⟩
  exact (StronglyMeasurable.integral_kernel (κ := κ) hg.stronglyMeasurable).measurable

theorem measurable_integral_prod_of_measurable_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : α → Measure β) (hμ : Measurable μ)
    (hP : ∀ a, IsProbabilityMeasure (μ a)) {f : α → β → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫ y, f a y ∂μ a := by
  let κ : Kernel α β := ⟨μ, hμ⟩
  have : IsMarkovKernel κ := ⟨hP⟩
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) hf.stronglyMeasurable).measurable

theorem main : SpinGlass.BP.GC.KernelAction := by
  intro hK V _ p hp q hq r hr
  have H := hK.2.2 V p hp

  have step : ∀ a ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc a 1,
      Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transitionLaw bx.1 a c bx.2) ∧
      (∀ b, Measurable (fun y ↦ p.transitionLaw b a c y)) ∧
      (∀ b x, IsProbabilityMeasure (p.transitionLaw b a c x)) ∧
      (∀ b x (g : (V → ℝ) → ℝ), Measurable g → (∃ C : ℝ, ∀ y, |g y| ≤ C) →
        Integrable g (p.transitionLaw b a c x) ∧
        p.transition b a c x g = ∫ y, g y ∂p.transitionLaw b a c x) := by
    intro a ha c hc
    obtain ⟨hM, hP⟩ := H.1 a ha c hc
    exact ⟨hM, fun b ↦ hM.comp measurable_prodMk_left, fun b x ↦ (hP b x).1,
      fun b x g hg hC ↦ (hP b x).2 g hg hC⟩
  obtain ⟨hMqr, -, hPqr, hEqr⟩ := step q hq r hr

  have partA : ∀ (f : (Bond V → ℝ) → (V → ℝ) → ℝ) (B : ℝ), Measurable (Function.uncurry f) →
      (∀ b y, |f b y| ≤ B) →
      Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transition bx.1 q r bx.2 (f bx.1)) ∧
        ∀ b x, |p.transition b q r x (f b)| ≤ B := by
    intro f B hf hB
    have hfb : ∀ b, Measurable (f b) := fun b ↦ Measurable.of_uncurry_left hf
    have hEq : (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transition bx.1 q r bx.2 (f bx.1)) =
        fun bx ↦ ∫ y, f bx.1 y ∂p.transitionLaw bx.1 q r bx.2 := by
      funext bx
      exact (hEqr bx.1 bx.2 (f bx.1) (hfb bx.1) ⟨B, hB bx.1⟩).2
    refine ⟨?_, fun b x ↦ ?_⟩
    · rw [hEq]
      refine measurable_integral_prod_of_measurable_measure
        (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transitionLaw bx.1 q r bx.2) hMqr
        (fun bx ↦ hPqr bx.1 bx.2) (f := fun bx y ↦ f bx.1 y) ?_
      exact hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · have := hPqr b x
      rw [(hEqr b x (f b) (hfb b) ⟨B, hB b⟩).2]
      exact abs_integral_le_of_prob _ (fun y ↦ hB b y)

  have partB : ∀ s ∈ Icc r 1, ∀ b x (f : (V → ℝ) → ℝ), Measurable f →
      (∃ B : ℝ, ∀ y, |f y| ≤ B) →
      p.transition b q s x f = p.transition b q r x (fun y ↦ p.transition b r s y f) := by
    intro s hs b x f hf hC
    obtain ⟨B, hB⟩ := hC
    have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
    have hqs1 : s ∈ Icc q 1 := ⟨le_trans hr.1 hs.1, hs.2⟩
    obtain ⟨-, hMrs, hPrs, hErs⟩ := step r hr0 s hs
    obtain ⟨-, -, hPqs, hEqs⟩ := step q hq s hqs1
    have hg : Measurable (fun y ↦ p.transition b r s y f) := by
      have e : (fun y ↦ p.transition b r s y f) = fun y ↦ ∫ z, f z ∂p.transitionLaw b r s y :=
        funext fun y ↦ (hErs b y f hf ⟨B, hB⟩).2
      rw [e]
      exact measurable_integral_of_measurable_measure
        (fun y ↦ p.transitionLaw b r s y) (hMrs b) hf
    have hgB : ∀ y, |p.transition b r s y f| ≤ B := fun y ↦ by
      have := hPrs b y
      rw [(hErs b y f hf ⟨B, hB⟩).2]
      exact abs_integral_le_of_prob _ (fun z ↦ hB z)
    have hbind := H.2.1 q hq r hr s hs b x
    have hint : Integrable f (p.transitionLaw b q s x) :=
      (hEqs b x f hf ⟨B, hB⟩).1
    rw [(hEqs b x f hf ⟨B, hB⟩).2, (hEqr b x (fun y ↦ p.transition b r s y f) hg ⟨B, hgB⟩).2]
    have e2 : ∀ y, p.transition b r s y f = ∫ z, f z ∂p.transitionLaw b r s y :=
      fun y ↦ (hErs b y f hf ⟨B, hB⟩).2
    simp_rw [e2]
    rw [← hbind]
    let η : Kernel (V → ℝ) (V → ℝ) := ⟨fun y ↦ p.transitionLaw b r s y, hMrs b⟩
    let κ : Kernel Unit (V → ℝ) := ⟨fun _ ↦ p.transitionLaw b q r x, measurable_const⟩
    have hi : Integrable f ((η ∘ₖ κ) ()) := by
      simpa [η, κ, Kernel.comp_apply, hbind] using hint
    have hcomp := Kernel.integral_comp (η := η) (κ := κ) (a := ()) (f := f) hi
    simpa [η, κ, Kernel.comp_apply] using hcomp

  have partC : q = r → ∀ b x (f : (V → ℝ) → ℝ), p.transition b q r x f = f x := by
    rintro rfl b x f
    simp [SpinGlass.BP.GRID0.Trial.transition, SpinGlass.BP.GRID0.Trial.segment,
      SpinGlass.gridHistoryMean]
  exact ⟨fun f B hf hB ↦ partA f B hf hB, fun s hs b x f hf hC ↦ partB s hs b x f hf hC, partC⟩

end SpinGlass.W.GC003
