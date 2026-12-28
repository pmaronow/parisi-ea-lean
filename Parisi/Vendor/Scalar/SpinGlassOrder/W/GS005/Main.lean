-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS005

open MeasureTheory ProbabilityTheory Set

noncomputable section

theorem bind_integral_formula {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (μ : α → Measure β) (hμ : Measurable μ)
    (hprob : ∀ a, IsProbabilityMeasure (μ a))
    (f : β → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    Integrable f (m.bind μ) ∧ ∫ y, f y ∂(m.bind μ) = ∫ a, ∫ y, f y ∂(μ a) ∂m := by
  let κ : Kernel α β := ⟨μ, hμ⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  let ν : Kernel Unit α := Kernel.const Unit m
  have hcomp : (κ ∘ₖ ν) () = m.bind μ := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    rfl
  have : IsProbabilityMeasure (m.bind μ) := by
    rw [← hcomp]
    infer_instance
  have hint : Integrable f (m.bind μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)
  refine ⟨hint, ?_⟩
  have h := Kernel.integral_comp (a := ()) (κ := ν) (η := κ) (f := f)
    (by rw [hcomp]; exact hint)
  rw [hcomp] at h
  exact h

theorem measurable_sectionMap {V : Type} (T : (Bond V → ℝ) × (V → ℝ) → Measure (V → ℝ))
    (hT : Measurable T) (hprob : ∀ p, IsProbabilityMeasure (T p)) :
    Measurable (fun p : (Bond V → ℝ) × (V → ℝ) ↦ (T p).map (Prod.mk p.1)) := by
  let κ : Kernel ((Bond V → ℝ) × (V → ℝ)) (V → ℝ) := ⟨T, hT⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  have hA : MeasurableSet {q : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) | (q.1.1, q.2) ∈ S} :=
    hS.preimage ((measurable_fst.fst).prodMk measurable_snd)
  have hk := Kernel.measurable_kernel_prodMk_left (κ := κ) hA
  have key : (fun p : (Bond V → ℝ) × (V → ℝ) ↦ ((T p).map (Prod.mk p.1)) S) =
      fun p ↦ κ p (Prod.mk p ⁻¹' {q : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) |
        (q.1.1, q.2) ∈ S}) := by
    funext p
    rw [Measure.map_apply measurable_prodMk_left hS]
    rfl
  show Measurable (fun p : (Bond V → ℝ) × (V → ℝ) ↦ ((T p).map (Prod.mk p.1)) S)
  rw [key]
  exact hk

theorem main : SpinGlass.BP.GS.HistoryLawExpectation := by
  unfold SpinGlass.BP.GS.HistoryLawExpectation
  intro hK hIH V _ p hp q hq
  unfold SpinGlass.BP.GRID0.GridKernel at hK
  have hT := (hK.2.2 V p hp).1 0 ⟨le_rfl, zero_le_one⟩ q hq
  have hTm : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.transitionLaw z.1 0 q z.2) :=
    hT.1
  have hTprob : ∀ z : (Bond V → ℝ) × (V → ℝ), IsProbabilityMeasure (p.transitionLaw z.1 0 q z.2) :=
    fun z => (hT.2 z.1 z.2).1
  have hTr : ∀ (b : Bond V → ℝ) (x : V → ℝ) (g : (V → ℝ) → ℝ), Measurable g →
      (∃ C : ℝ, ∀ y, |g y| ≤ C) →
      p.transition b 0 q x g = ∫ y, g y ∂p.transitionLaw b 0 q x := fun b x g hg hgC =>
    ((hT.2 b x).2 g hg hgC).2
  have hLaw : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw
    infer_instance
  let G : Disorder V → (Bond V → ℝ) × (V → ℝ) :=
    fun ω ↦ ((fun e ↦ ω (.inl e)), fieldValue ω)
  have hG : Measurable G :=
    Measurable.prodMk (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _)
      (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply _)
  have hKm : Measurable (fun ω : Disorder V ↦
      (p.transitionLaw (fun e ↦ ω (.inl e)) 0 q (fieldValue ω)).map
        (fun y ↦ ((fun e ↦ ω (.inl e)), y))) :=
    (measurable_sectionMap (fun z ↦ p.transitionLaw z.1 0 q z.2) hTm hTprob).comp hG
  have hKprob : ∀ ω : Disorder V, IsProbabilityMeasure
      ((p.transitionLaw (fun e ↦ ω (.inl e)) 0 q (fieldValue ω)).map
        (fun y ↦ ((fun e ↦ ω (.inl e)), y))) := fun ω => by
    have := hTprob ((fun e ↦ ω (.inl e)), fieldValue ω)
    exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr this
  unfold SpinGlass.BP.GS.historyLaw
  refine ⟨?_, ?_⟩
  · have : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := hLaw
    constructor
    have h1 : ∀ ω : Disorder V, (p.transitionLaw (fun e ↦ ω (.inl e)) 0 q (fieldValue ω)).map
        (fun y ↦ ((fun e ↦ ω (.inl e)), y)) univ = 1 := fun ω => by
      have := hKprob ω
      exact measure_univ
    rw [Measure.bind_apply MeasurableSet.univ hKm.aemeasurable]
    simp [h1]
  · intro f hf hbd
    obtain ⟨C, hC⟩ := hbd
    have : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := hLaw
    have hfz := bind_integral_formula (gridDisorderLaw p.variances.1 p.variances.2.2)
      (fun ω ↦ (p.transitionLaw (fun e ↦ ω (.inl e)) 0 q (fieldValue ω)).map
        (fun y ↦ ((fun e ↦ ω (.inl e)), y)))
      hKm hKprob f hf C hC
    refine ⟨hfz.1, ?_⟩
    rw [hfz.2]
    rw [hIH V p hp q hq (fun b x ↦ f (b, x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hmeas : Measurable (fun y : V → ℝ ↦ f ((fun e ↦ ω (.inl e)), y)) :=
      hf.comp measurable_prodMk_left
    rw [integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]
    exact hTr _ _ _ hmeas ⟨C, fun y => hC _⟩

end

end SpinGlass.W.GS005
