-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS006

open MeasureTheory ProbabilityTheory Set
open SpinGlass.BP.GRID0

theorem transition_eq_integral {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a 1)
    (x : V → ℝ) (g : (V → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    p.transition b a t x g = ∫ y, g y ∂p.transitionLaw b a t x :=
  ((((hK.2.2 V p hp).1 a ha t ht).2 b x).2 g hg ⟨C, hC⟩).2

noncomputable def transitionKernel {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) :
    Kernel (V → ℝ) (V → ℝ) :=
  ⟨fun y ↦ p.transitionLaw b q r y, by
    have hmeas := ((hK.2.2 V p hp).1 q hq r hr).1
    exact hmeas.comp (measurable_const.prodMk measurable_id)⟩

instance transitionKernel_markov {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) :
    IsMarkovKernel (transitionKernel hK p hp b hq hr) :=
  ⟨fun y ↦ ((((hK.2.2 V p hp).1 q hq r hr).2 b y).1)⟩

theorem abs_transition_le {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a 1)
    (x : V → ℝ) (g : (V → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    |p.transition b a t x g| ≤ C := by
  rw [transition_eq_integral hK p hp b ha ht x g hg C hC]
  have hprob := (((hK.2.2 V p hp).1 a ha t ht).2 b x).1
  have h := norm_integral_le_of_norm_le_const (μ := p.transitionLaw b a t x) (C := C)
    (f := g) (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
  simpa [Real.norm_eq_abs] using h

theorem measurable_transition {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1)
    (g : (V → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    Measurable (fun y ↦ p.transition b q r y g) := by
  have hfun : (fun y ↦ p.transition b q r y g) =
      fun y ↦ ∫ z, g z ∂(transitionKernel hK p hp b hq hr) y := by
    funext y
    exact transition_eq_integral hK p hp b hq hr y g hg C hC
  rw [hfun]
  exact (StronglyMeasurable.integral_kernel (κ := transitionKernel hK p hp b hq hr)
    hg.stronglyMeasurable).measurable

theorem transition_comp {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) (b : Bond V → ℝ) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1)
    (x : V → ℝ) (g : (V → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    p.transition b 0 q x (fun y ↦ p.transition b q r y g) = p.transition b 0 r x g := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have hF : ∀ y, |p.transition b q r y g| ≤ C :=
    fun y ↦ abs_transition_le hK p hp b hq hr y g hg C hC
  have hFm := measurable_transition hK p hp b hq hr g hg C hC

  let ρ : Kernel Unit (V → ℝ) := Kernel.const Unit (p.transitionLaw b 0 q x)
  have hρ : IsMarkovKernel ρ :=
    ⟨fun _ ↦ (((hK.2.2 V p hp).1 0 h0 q hq).2 b x).1⟩
  have hcomp : (transitionKernel hK p hp b hq hr ∘ₖ ρ) () = p.transitionLaw b 0 r x := by
    rw [Kernel.comp_apply]
    exact ((hK.2.2 V p hp).2.1 0 h0 q hq r hr b x)
  have hint : Integrable g ((transitionKernel hK p hp b hq hr ∘ₖ ρ) ()) := by
    rw [hcomp]
    exact (((((hK.2.2 V p hp).1 0 h0 r hr0).2 b x).2 g hg ⟨C, hC⟩).1)
  have key := Kernel.integral_comp (η := transitionKernel hK p hp b hq hr) (κ := ρ)
    (a := ()) hint
  calc p.transition b 0 q x (fun y ↦ p.transition b q r y g)
      = ∫ y, p.transition b q r y g ∂p.transitionLaw b 0 q x :=
        transition_eq_integral hK p hp b h0 hq x _ hFm _ hF
    _ = ∫ y, ∫ z, g z ∂(transitionKernel hK p hp b hq hr) y ∂ρ () := by
        simp only [ρ, Kernel.const_apply]
        congr 1
        funext y
        exact transition_eq_integral hK p hp b hq hr y g hg C hC
    _ = ∫ z, g z ∂((transitionKernel hK p hp b hq hr ∘ₖ ρ) ()) := key.symm
    _ = ∫ z, g z ∂p.transitionLaw b 0 r x := by rw [hcomp]
    _ = p.transition b 0 r x g :=
        (transition_eq_integral hK p hp b h0 hr0 x g hg C hC).symm

theorem main : SpinGlass.BP.GS.HistoryTower := by
  intro hK hIHF V _ p hp q hq r hr f hf hb
  obtain ⟨C, hC⟩ := hb
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  rw [hIHF V p hp q hq, hIHF V p hp r hr0]
  congr 1
  funext ω
  have hg : Measurable (fun y : V → ℝ ↦ f ((fun e ↦ ω (.inl e)), y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact transition_comp hK p hp (fun e ↦ ω (.inl e)) hq hr (fieldValue ω)
    (fun y ↦ f ((fun e ↦ ω (.inl e)), y)) hg C (fun y ↦ hC _)

end SpinGlass.W.GS006
