-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GVD.Statements
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.CompNotation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GVD003

open MeasureTheory ProbabilityTheory Filter Set
open SpinGlass SpinGlass.BP.GRID0
open scoped ENNReal

noncomputable section

theorem integral_bind_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (k : Ω → Measure Y) (hk : Measurable k) (f : Y → ℝ)
    (hf : Integrable f (μ.bind k)) :
    ∫ y, f y ∂(μ.bind k) = ∫ ω, ∫ y, f y ∂(k ω) ∂μ := by
  let κ : Kernel Ω Y := ⟨k, hk⟩
  let ν : Kernel Unit Ω := Kernel.const Unit μ
  have hbind : μ.bind k = (κ ∘ₖ ν) () := by
    rw [Kernel.comp_apply]
    rfl
  rw [hbind] at hf ⊢
  rw [Kernel.integral_comp hf]
  rfl

theorem measurable_param_integral {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
    (T : P → Measure Y) (hT : Measurable T) (hP : ∀ a, IsProbabilityMeasure (T a))
    (F : P × Y → ℝ) (hF : Measurable F) :
    Measurable fun a ↦ ∫ y, F (a, y) ∂T a := by
  let κ : Kernel P Y := ⟨T, hT⟩
  have : IsMarkovKernel κ := ⟨hP⟩
  exact (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem measurable_map_pair {Ω P Y B : Type*} [MeasurableSpace Ω] [MeasurableSpace P]
    [MeasurableSpace Y] [MeasurableSpace B]
    (T : P → Measure Y) (hT : Measurable T) (hP : ∀ a, IsProbabilityMeasure (T a))
    (G : Ω → P) (hG : Measurable G) (b : Ω → B) (hb : Measurable b) :
    Measurable fun ω ↦ (T (G ω)).map (fun y ↦ (b ω, y)) := by
  let κ : Kernel P Y := ⟨T, hT⟩
  have : IsMarkovKernel κ := ⟨hP⟩
  let κ' : Kernel Ω Y := κ.comap G hG
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hset : MeasurableSet {p : Ω × Y | (b p.1, p.2) ∈ s} :=
    hs.preimage ((hb.comp measurable_fst).prodMk measurable_snd)
  have hmeas := Kernel.measurable_kernel_prodMk_left (κ := κ') hset
  have heq : ∀ ω, (T (G ω)).map (fun y ↦ (b ω, y)) s =
      κ' ω (Prod.mk ω ⁻¹' {p : Ω × Y | (b p.1, p.2) ∈ s}) := by
    intro ω
    have hm : Measurable (fun y : Y ↦ (b ω, y)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm hs]
    rfl
  simp only [heq]
  exact hmeas

theorem segment_zero_list (L : List ℝ) (h0 : L.head? = some 0)
    (hpair : L.Pairwise (· < ·)) (q : ℝ) (hq : 0 ≤ q) :
    (if (0 : ℝ) = q then [0] else 0 :: L.filter (fun t ↦ 0 < t ∧ t < q) ++ [q]) =
      L.filter (fun r ↦ r < q) ++ [q] := by
  cases L with
  | nil => simp at h0
  | cons a rest =>
    have ha : a = 0 := by simpa using h0
    subst ha
    have hpos : ∀ t ∈ rest, 0 < t := (List.pairwise_cons.1 hpair).1
    by_cases hq0 : (0 : ℝ) = q
    · subst hq0
      have hnil : (0 :: rest).filter (fun r ↦ r < 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_cons.1 ht with h | h
        · subst h; simp
        · have := hpos t h; simp; linarith
      simp [hnil]
    · have hqpos : 0 < q := lt_of_le_of_ne hq hq0
      simp only [hq0, ↓reduceIte]
      have hrest : rest.filter (fun t ↦ 0 < t ∧ t < q) = rest.filter (fun r ↦ r < q) := by
        apply List.filter_congr
        intro t ht
        simp [hpos t ht]
      have h1 : (0 :: rest).filter (fun t ↦ 0 < t ∧ t < q) = rest.filter (fun r ↦ r < q) := by
        rw [List.filter_cons_of_neg (by simp), hrest]
      have h2 : (0 :: rest).filter (fun r ↦ r < q) = 0 :: rest.filter (fun r ↦ r < q) := by
        simp [hqpos]
      rw [h1, h2]

theorem segment_zero_eq {V : Type} [Fintype V] (p : Trial V) (hp : p.Valid) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    p.segment 0 q = p.levels.filter (fun r ↦ r < q) ++ [q] := by
  obtain ⟨-, -, hgrid⟩ := hp
  obtain ⟨h0, -, hpair, -⟩ := hgrid
  have := segment_zero_list p.levels h0 hpair q hq.1
  unfold Trial.segment
  exact this

theorem expectAt_eq_transition {V : Type} [Fintype V] (p : Trial V) (hp : p.Valid) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) (g : (Bond V → ℝ) → (V → ℝ) → ℝ) :
    p.expectAt q g = ∫ ω, p.transition (fun e ↦ ω (Sum.inl e)) 0 q (fieldValue ω)
      (g (fun e ↦ ω (Sum.inl e))) ∂gridDisorderLaw p.variances.1 p.variances.2.2 := by
  unfold Trial.expectAt Trial.transition
  rw [segment_zero_eq p hp q hq]

def historyKernel {V : Type} [Fintype V] (p : Trial V) (q : ℝ) (ω : Disorder V) :
    Measure ((Bond V → ℝ) × (V → ℝ)) :=
  (p.transitionLaw (fun e ↦ ω (Sum.inl e)) 0 q (fieldValue ω)).map
    (fun y ↦ ((fun e ↦ ω (Sum.inl e)), y))

theorem transition_tower (hK : GridKernel) {V : Type} [Fintype V] (p : Trial V) (hp : p.Valid)
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ) (x0 : V → ℝ)
    (F : (V → ℝ) → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ y, |F y| ≤ C) :
    p.transition b 0 q x0 (fun z ↦ p.transition b q r z F) = p.transition b 0 r x0 F := by
  have hGK := hK
  unfold GridKernel at hGK
  obtain ⟨-, -, hG⟩ := hGK
  obtain ⟨hTr, hComp, -⟩ := hG V p hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  obtain ⟨-, hK0⟩ := hTr 0 h0 q hq
  obtain ⟨-, hKr⟩ := hTr 0 h0 r hr0
  obtain ⟨hmQR, hKQR⟩ := hTr q hq r hr
  have hcomp := hComp 0 h0 q hq r hr b x0
  have hi : ∀ z, p.transition b q r z F = ∫ y, F y ∂(p.transitionLaw b q r z) :=
    fun z ↦ ((hKQR b z).2 F hF ⟨C, hC⟩).2
  have hKmeas : Measurable (fun z ↦ p.transitionLaw b q r z) :=
    hmQR.comp measurable_prodMk_left
  have hPQR : ∀ z, IsProbabilityMeasure (p.transitionLaw b q r z) := fun z ↦ (hKQR b z).1
  have hbd : ∀ z, |p.transition b q r z F| ≤ C := by
    intro z
    have := hPQR z
    rw [hi z, ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := p.transitionLaw b q r z) (C := C) (f := F)
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
    simpa using this
  have hh : Measurable (fun z ↦ p.transition b q r z F) := by
    have hfun : (fun z ↦ p.transition b q r z F) =
        fun z ↦ ∫ y, F y ∂(p.transitionLaw b q r z) := funext hi
    rw [hfun]
    exact measurable_param_integral (fun z ↦ p.transitionLaw b q r z) hKmeas hPQR
      (fun w ↦ F w.2) (hF.comp measurable_snd)
  have hbind_int : Integrable F
      ((p.transitionLaw b 0 q x0).bind (fun z ↦ p.transitionLaw b q r z)) := by
    have := (hK0 b x0).1
    have : IsProbabilityMeasure
        ((p.transitionLaw b 0 q x0).bind (fun z ↦ p.transitionLaw b q r z)) :=
      isProbabilityMeasure_bind hKmeas.aemeasurable (Filter.Eventually.of_forall hPQR)
    exact Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
  rw [((hK0 b x0).2 _ hh ⟨C, hbd⟩).2]
  have hstep := integral_bind_eq (p.transitionLaw b 0 q x0) (fun z ↦ p.transitionLaw b q r z)
    hKmeas F hbind_int
  simp only [hi]
  rw [← hstep, hcomp]
  exact ((hKr b x0).2 F hF ⟨C, hC⟩).2.symm

theorem main : SpinGlass.BP.GVD.HistoryExpectations := by
  intro hK V hV p hp q hq
  have hGK := hK
  unfold GridKernel at hGK
  obtain ⟨-, -, hG⟩ := hGK
  obtain ⟨hTr, -⟩ := hG V p hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hmeas0, hK0⟩ := hTr 0 h0 q hq
  have hP0 : ∀ bx : (Bond V → ℝ) × (V → ℝ),
      IsProbabilityMeasure (p.transitionLaw bx.1 0 q bx.2) := fun bx ↦ (hK0 bx.1 bx.2).1
  have hprob : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw
    infer_instance
  have hB : Measurable (fun ω : Disorder V ↦ fun e : Bond V ↦ ω (Sum.inl e)) :=
    measurable_pi_iff.mpr (fun e ↦ measurable_pi_apply _)
  have hX : Measurable (fun ω : Disorder V ↦ fieldValue ω) :=
    measurable_pi_iff.mpr (fun x ↦ measurable_pi_apply _)
  have hkS : Measurable (historyKernel p q) := by
    unfold historyKernel
    exact measurable_map_pair (Ω := Disorder V) (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
        p.transitionLaw bx.1 0 q bx.2) hmeas0 hP0
      (fun ω : Disorder V ↦ ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)) (hB.prodMk hX)
      (fun ω : Disorder V ↦ fun e : Bond V ↦ ω (Sum.inl e)) hB
  have hH : SpinGlass.BP.GVD.historyLaw p q =
      (gridDisorderLaw p.variances.1 p.variances.2.2).bind (historyKernel p q) := rfl
  have hHprob : IsProbabilityMeasure (SpinGlass.BP.GVD.historyLaw p q) := by
    rw [hH]
    refine isProbabilityMeasure_bind hkS.aemeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    unfold historyKernel
    have := hP0 ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)
    infer_instance
  refine ⟨hHprob, fun f hf hC ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC
  have hfint : Integrable f (SpinGlass.BP.GVD.historyLaw p q) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun bx ↦ by simpa [Real.norm_eq_abs] using hC bx)
  have hfint' : Integrable f ((gridDisorderLaw p.variances.1 p.variances.2.2).bind
      (historyKernel p q)) := by
    rw [← hH]
    exact hfint
  have hHint : ∫ bx, f bx ∂SpinGlass.BP.GVD.historyLaw p q =
      ∫ ω, p.transition (fun e ↦ ω (Sum.inl e)) 0 q (fieldValue ω)
        (fun y ↦ f ((fun e ↦ ω (Sum.inl e)), y))
        ∂gridDisorderLaw p.variances.1 p.variances.2.2 := by
    rw [hH, integral_bind_eq _ _ hkS f hfint']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    unfold historyKernel
    have hm : Measurable (fun y : V → ℝ ↦ ((fun e : Bond V ↦ ω (Sum.inl e)), y)) :=
      measurable_const.prodMk measurable_id
    dsimp only
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact ((hK0 _ _).2 (fun y ↦ f ((fun e ↦ ω (Sum.inl e)), y))
      (hf.comp measurable_prodMk_left) ⟨C, fun y ↦ hC _⟩).2.symm
  refine ⟨hfint, ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · rw [expectAt_eq_transition p hp q hq, hHint]
  · obtain ⟨hmQR, hKQR⟩ := hTr q hq r hr
    have hfun : (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
        p.transition bx.1 q r bx.2 (fun y ↦ f (bx.1, y))) =
        fun bx ↦ ∫ y, f (bx.1, y) ∂(p.transitionLaw bx.1 q r bx.2) := by
      funext bx
      exact ((hKQR bx.1 bx.2).2 (fun y ↦ f (bx.1, y)) (hf.comp measurable_prodMk_left)
        ⟨C, fun y ↦ hC _⟩).2
    rw [hfun]
    exact measurable_param_integral (fun bx ↦ p.transitionLaw bx.1 q r bx.2) hmQR
      (fun bx ↦ (hKQR bx.1 bx.2).1)
      (fun z : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦ f (z.1.1, z.2))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  · have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
    rw [expectAt_eq_transition p hp q hq, expectAt_eq_transition p hp r hr0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact transition_tower hK p hp hq hr (fun e ↦ ω (Sum.inl e)) (fieldValue ω)
      (fun y ↦ f ((fun e ↦ ω (Sum.inl e)), y)) (hf.comp measurable_prodMk_left) C
      (fun y ↦ hC _)

end

end SpinGlass.W.GVD003

end
