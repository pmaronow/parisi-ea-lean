-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK021

open MeasureTheory ProbabilityTheory Set
open SpinGlass.BP SpinGlass.BP.GK
open scoped ENNReal

noncomputable section

theorem integrable_of_bdd {β : Type} [MeasurableSpace β] (μ : Measure β) [IsFiniteMeasure μ]
    (f : β → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y ↦ by
    simpa [Real.norm_eq_abs] using hC y)

theorem abs_integral_le_of_bdd {β : Type} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (f : β → ℝ) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    |∫ y, f y ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
  simpa [Real.norm_eq_abs] using h

theorem integral_bind_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : α → Measure β) (hκ : Measurable κ)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) (f : β → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(μ.bind κ) = ∫ a, ∫ y, f y ∂κ a ∂μ := by
  let η : Kernel α β := ⟨κ, hκ⟩
  have : IsMarkovKernel η := ⟨fun a ↦ hκp a⟩
  let ν : Kernel Unit α := Kernel.const Unit μ
  have hcomp : (η ∘ₖ ν) () = μ.bind κ := rfl
  have hint : Integrable f ((η ∘ₖ ν) ()) := by
    rw [hcomp]
    have : IsProbabilityMeasure (μ.bind κ) :=
      isProbabilityMeasure_bind hκ.aemeasurable (ae_of_all _ hκp)
    exact integrable_of_bdd _ f hf C hC
  have key := Kernel.integral_comp (η := η) (κ := ν) (a := ()) hint
  rw [hcomp] at key
  rw [key]
  rfl

theorem measurable_bind_param {P α β : Type} [MeasurableSpace P] [MeasurableSpace α]
    [MeasurableSpace β] (μ : P → Measure α) (hμ : Measurable μ)
    (hμp : ∀ p, IsProbabilityMeasure (μ p))
    (g : P × α → Measure β) (hg : Measurable g) :
    Measurable (fun p ↦ (μ p).bind (fun y ↦ g (p, y))) := by
  let κ : Kernel P α := ⟨μ, hμ⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ hμp p⟩
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  have hsimp : ∀ p, (μ p).bind (fun y ↦ g (p, y)) s = ∫⁻ y, g (p, y) s ∂μ p := fun p ↦
    Measure.bind_apply hs (hg.comp measurable_prodMk_left).aemeasurable
  simp_rw [hsimp]
  exact Measurable.lintegral_kernel_prod_right (κ := κ)
    (f := fun p y ↦ g (p, y) s) ((Measure.measurable_coe hs).comp hg)

theorem dirac_core (V : Type) [Fintype V] :
    IsFieldKernel (fun bx : Coefficients V ↦ Measure.dirac bx.2) (fun bx f ↦ f bx.2) := by
  unfold IsFieldKernel
  refine ⟨Measure.measurable_dirac.comp measurable_snd, fun bx ↦ ⟨inferInstance, ?_⟩⟩
  intro f hf hfb
  obtain ⟨C, hC⟩ := hfb
  exact ⟨integrable_of_bdd _ f hf C hC, (integral_dirac f bx.2).symm⟩

theorem dirac_isFieldKernel (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) (tail : List ℝ)
    (levels : List ℝ) (hlev : levels.length ≤ 1) :
    IsFieldKernel (fun bx : Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 c ν tail f levels bx.2) := by
  rcases levels with _ | ⟨q, _ | ⟨r, rest⟩⟩
  · exact dirac_core V
  · exact dirac_core V
  · simp at hlev

theorem transition_isFieldKernel (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter)
    (hstep : ∀ (q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (tail : List ℝ) (levels : List ℝ) :
    IsFieldKernel (fun bx : Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 c ν tail f levels bx.2) := by
  induction levels with
  | nil => exact dirac_isFieldKernel V c ν tail [] (by simp)
  | cons q rest ih =>
    rcases rest with _ | ⟨r, rest'⟩
    · exact dirac_isFieldKernel V c ν tail [q] (by simp)
    · obtain ⟨hK2meas, hK2⟩ := ih
      obtain ⟨hK1meas, hK1⟩ := hstep q r (rest' ++ tail)
      have hK : ∀ bx : Coefficients V,
          GRID0.transitionLawAlong bx.1 c ν tail (q :: r :: rest') bx.2 =
            (GRID0.tiltedStepLaw bx.1 c ν q r (rest' ++ tail) bx.2).bind
              (fun y ↦ GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y) :=
        fun _ ↦ rfl
      have hG : ∀ (bx : Coefficients V) (f : (V → ℝ) → ℝ),
          gridHistoryMean bx.1 c ν tail f (q :: r :: rest') bx.2 =
            tiltedGridStep bx.1 c ν q r (rest' ++ tail) bx.2
              (fun y ↦ gridHistoryMean bx.1 c ν tail f (r :: rest') y) :=
        fun _ _ ↦ rfl
      have hjoint : Measurable (fun p : Coefficients V × (V → ℝ) ↦
          GRID0.transitionLawAlong p.1.1 c ν tail (r :: rest') p.2) :=
        hK2meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hκ : ∀ bx : Coefficients V, Measurable (fun y : V → ℝ ↦
          GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y) :=
        fun bx ↦ hjoint.comp (measurable_const.prodMk measurable_id)
      have hbprob : ∀ bx : Coefficients V, IsProbabilityMeasure
          ((GRID0.tiltedStepLaw bx.1 c ν q r (rest' ++ tail) bx.2).bind
            (fun y ↦ GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y)) := by
        intro bx
        have := (hK1 bx).1
        exact isProbabilityMeasure_bind (hκ bx).aemeasurable
          (ae_of_all _ fun y ↦ (hK2 (bx.1, y)).1)
      unfold IsFieldKernel
      refine ⟨?_, fun bx ↦ ⟨hbprob bx, fun f hf hfb ↦ ?_⟩⟩
      · rw [show (fun bx : Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail
              (q :: r :: rest') bx.2) = fun bx ↦ (GRID0.tiltedStepLaw bx.1 c ν q r
              (rest' ++ tail) bx.2).bind (fun y ↦ GRID0.transitionLawAlong bx.1 c ν tail
              (r :: rest') y) from funext hK]
        exact measurable_bind_param (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r
          (rest' ++ tail) bx.2) hK1meas (fun bx ↦ (hK1 bx).1)
          (fun p ↦ GRID0.transitionLawAlong p.1.1 c ν tail (r :: rest') p.2) hjoint
      · obtain ⟨C, hC⟩ := hfb
        have hgeq : ∀ y, gridHistoryMean bx.1 c ν tail f (r :: rest') y =
            ∫ z, f z ∂(GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y) :=
          fun y ↦ ((hK2 (bx.1, y)).2 f hf ⟨C, hC⟩).2
        have hgmeas : Measurable (fun y ↦ gridHistoryMean bx.1 c ν tail f (r :: rest') y) := by
          have hfun : (fun y ↦ gridHistoryMean bx.1 c ν tail f (r :: rest') y) =
              fun y ↦ ∫ z, f z ∂(GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y) :=
            funext hgeq
          rw [hfun]
          let κ : Kernel (V → ℝ) (V → ℝ) :=
            ⟨fun y ↦ GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y, hκ bx⟩
          have : IsMarkovKernel κ := ⟨fun y ↦ (hK2 (bx.1, y)).1⟩
          exact (StronglyMeasurable.integral_kernel (κ := κ) hf.stronglyMeasurable).measurable
        have hgb : ∀ y, |gridHistoryMean bx.1 c ν tail f (r :: rest') y| ≤ C := by
          intro y
          rw [hgeq y]
          have := (hK2 (bx.1, y)).1
          exact abs_integral_le_of_bdd _ f C hC
        obtain ⟨_, hgeqI⟩ := (hK1 bx).2
          (fun y ↦ gridHistoryMean bx.1 c ν tail f (r :: rest') y) hgmeas ⟨C, hgb⟩
        have := (hK1 bx).1
        have hbind := integral_bind_eq (GRID0.tiltedStepLaw bx.1 c ν q r (rest' ++ tail) bx.2)
          (fun y ↦ GRID0.transitionLawAlong bx.1 c ν tail (r :: rest') y) (hκ bx)
          (fun y ↦ (hK2 (bx.1, y)).1) f hf C hC
        have := hbprob bx
        show Integrable f (GRID0.transitionLawAlong bx.1 c ν tail (q :: r :: rest') bx.2) ∧
          gridHistoryMean bx.1 c ν tail f (q :: r :: rest') bx.2 =
            ∫ y, f y ∂(GRID0.transitionLawAlong bx.1 c ν tail (q :: r :: rest') bx.2)
        rw [hK bx, hG bx f]
        exact ⟨integrable_of_bdd _ f hf C hC,
          hgeqI.trans ((integral_congr_ae (ae_of_all _ hgeq)).trans hbind.symm)⟩

theorem main : SpinGlass.BP.GK.TransitionAlongKernel := by
  unfold SpinGlass.BP.GK.TransitionAlongKernel
  intro V inst c ν hstep tail levels
  exact transition_isFieldKernel V c ν hstep tail levels

end

end SpinGlass.W.GK021
