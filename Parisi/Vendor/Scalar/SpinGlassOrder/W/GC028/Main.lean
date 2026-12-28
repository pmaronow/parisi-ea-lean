-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

namespace SpinGlass.W.GC028

open MeasureTheory Set SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GC
open scoped BigOperators Classical

noncomputable section

section MatrixBounds

variable {n : Type} [Fintype n]

theorem abs_mul_self_entry_le (D : Matrix n n ℝ) (B : ℝ) (hD : ∀ i j, |D i j| ≤ B) (i j : n) :
    |(D * D) i j| ≤ (Fintype.card n : ℝ) * (B * B) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hD i j)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |D i k * D k j| ≤ ∑ _k : n, B * B :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hD i k) (hD k j) (abs_nonneg _) hB
    _ = (Fintype.card n : ℝ) * (B * B) := by simp

theorem abs_trace_mul_self_le (D : Matrix n n ℝ) (B : ℝ) (hD : ∀ i j, |D i j| ≤ B) :
    |Matrix.trace (D * D)| ≤ (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * (B * B)) := by
  show |∑ i, (D * D) i i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(D * D) i i| ≤ ∑ _i : n, (Fintype.card n : ℝ) * (B * B) :=
        Finset.sum_le_sum fun i _ ↦ abs_mul_self_entry_le D B hD i i
    _ = _ := by simp

theorem abs_trace_le (D : Matrix n n ℝ) (B : ℝ) (hD : ∀ i j, |D i j| ≤ B) :
    |Matrix.trace D| ≤ (Fintype.card n : ℝ) * B := by
  show |∑ i, D i i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |D i i| ≤ ∑ _i : n, B := Finset.sum_le_sum fun i _ ↦ hD i i
    _ = _ := by simp

end MatrixBounds

theorem integral_sum_transition {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    (T : (α → ℝ) → ℝ)
    (hT : ∀ f : α → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f μ ∧ T f = ∫ y, f y ∂μ)
    (g : ι → α → ℝ) (C : ℝ) (hm : ∀ i, Measurable (g i)) (hC : ∀ i y, |g i y| ≤ C) :
    T (fun y ↦ ∑ i, g i y) = ∑ i, T (g i) := by
  have hbd : ∀ y, |∑ i, g i y| ≤ (Fintype.card ι : ℝ) * C := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |g i y| ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ hC i y
      _ = _ := by simp
  have hmeas : Measurable (fun y ↦ ∑ i, g i y) := Finset.measurable_sum _ fun i _ ↦ hm i
  rw [(hT _ hmeas ⟨_, hbd⟩).2, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ (hT (g i) (hm i) ⟨C, hC i⟩).2.symm
  · intro i _
    exact (hT (g i) (hm i) ⟨C, hC i⟩).1

section Initial

variable {V : Type} [Fintype V]

theorem integrable_initial (p : Trial V) (F : (Bond V → ℝ) → (V → ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F)) (C : ℝ) (hC : ∀ b x, |F b x| ≤ C) :
    Integrable (fun ω : Disorder V ↦ F (fun e ↦ ω (.inl e)) (fieldValue ω))
      (gridDisorderLaw p.variances.1 p.variances.2.2) := by
  have hψ : Measurable (fun ω : Disorder V ↦ ((fun e ↦ ω (.inl e)), fieldValue ω)) :=
    (measurable_pi_iff.2 fun e ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun x ↦ measurable_pi_apply _)
  have hmeas : Measurable (fun ω : Disorder V ↦ F (fun e ↦ ω (.inl e)) (fieldValue ω)) :=
    hF.comp hψ
  have : IsFiniteMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw; infer_instance
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC _ _

theorem initialExpectation_sub (p : Trial V) (F G : (Bond V → ℝ) → (V → ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F)) (CF : ℝ) (hFb : ∀ b x, |F b x| ≤ CF)
    (hG : Measurable (Function.uncurry G)) (CG : ℝ) (hGb : ∀ b x, |G b x| ≤ CG) :
    initialExpectation p (fun b x ↦ F b x - G b x) =
      initialExpectation p F - initialExpectation p G :=
  integral_sub (integrable_initial p F hF CF hFb) (integrable_initial p G hG CG hGb)

theorem initialExpectation_const_mul (p : Trial V) (k : ℝ) (F : (Bond V → ℝ) → (V → ℝ) → ℝ) :
    initialExpectation p (fun b x ↦ k * F b x) = k * initialExpectation p F :=
  integral_const_mul k (fun ω : Disorder V ↦ F (fun e ↦ ω (.inl e)) (fieldValue ω))

end Initial

def gMag {V : Type} [Fintype V] (p : Trial V) (r : ℝ) : (Bond V → ℝ) → (V → ℝ) → ℝ :=
  fun b x ↦ ∑ i, p.magnetization b r x i * p.magnetization b r x i

def trHess {V : Type} [Fintype V] (p : Trial V) (r : ℝ) : (Bond V → ℝ) → (V → ℝ) → ℝ :=
  fun b x ↦ Matrix.trace (p.hessian b r x)

def trSq {V : Type} [Fintype V] (p : Trial V) (r : ℝ) : (Bond V → ℝ) → (V → ℝ) → ℝ :=
  fun b x ↦ Matrix.trace (p.hessian b r x * p.hessian b r x)

theorem main : SpinGlass.BP.GC.TraceIncrements := by
  unfold SpinGlass.BP.GC.TraceIncrements
  intro hK hKA hCum hHist hInit V _ p hp hBH hCSR hCMF hMean
  obtain ⟨B, hB⟩ := hBH
  obtain ⟨-, -, hV⟩ := id hK
  obtain ⟨hTr, -, -, -, -, -, -, hMagB, hCont, -⟩ := hV V p hp
  obtain ⟨hMono, hCumI, -⟩ := hCum V p hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

  have hTL : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x (f : (V → ℝ) → ℝ), Measurable f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b 0 r x) ∧
        p.transition b 0 r x f = ∫ y, f y ∂p.transitionLaw b 0 r x :=
    fun r hr b x f hf hC => ((hTr 0 h0 r hr).2 b x).2 f hf hC
  have hid : ∀ b x (f : (V → ℝ) → ℝ), p.transition b 0 0 x f = f x :=
    fun b x f => ((hKA hK V p hp 0 h0 0 h0).2.2 rfl) b x f
  have hTB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (f : (Bond V → ℝ) → (V → ℝ) → ℝ) (C : ℝ),
      Measurable (Function.uncurry f) → (∀ b y, |f b y| ≤ C) →
      Measurable (Function.uncurry (fun b x ↦ p.transition b 0 r x (f b))) ∧
        ∀ b x, |p.transition b 0 r x (f b)| ≤ C :=
    fun r hr f C hf hC => (hKA hK V p hp 0 h0 r hr).1 f C hf hC
  have hE0 : ∀ F : (Bond V → ℝ) → (V → ℝ) → ℝ,
      p.expectAt 0 F = initialExpectation p F := by
    intro F
    rw [hHist V p hp 0 h0 F]
    congr 1
    funext b x
    exact hid b x (F b)
  have hEr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ F : (Bond V → ℝ) → (V → ℝ) → ℝ,
      p.expectAt r F = initialExpectation p (fun b x ↦ p.transition b 0 r x (F b)) :=
    fun r hr F => hHist V p hp r hr F

  have hcomp : ∀ q ∈ Icc (0 : ℝ) 1, Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
      (p.potential w.1 q w.2, p.magnetization w.1 q w.2, p.hessian w.1 q w.2)) := by
    intro q hq
    have hf : Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
        ((q, w) : ℝ × ((Bond V → ℝ) × (V → ℝ)))) := by fun_prop
    exact hCont.comp_continuous hf fun w ↦ Set.mk_mem_prod hq (Set.mem_univ _)
  have hmagc : ∀ q ∈ Icc (0 : ℝ) 1, Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
      p.magnetization w.1 q w.2) := fun q hq => (hcomp q hq).snd.fst
  have hhessc : ∀ q ∈ Icc (0 : ℝ) 1, Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
      p.hessian w.1 q w.2) := fun q hq => (hcomp q hq).snd.snd
  have hsl : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b : Bond V → ℝ, Continuous (fun y : V → ℝ ↦
      p.hessian b q y) := by
    intro q hq b
    have hf : Continuous (fun y : V → ℝ ↦ ((b, y) : (Bond V → ℝ) × (V → ℝ))) := by fun_prop
    exact (hhessc q hq).comp hf
  have hslm : ∀ q ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (i : V), Continuous (fun y : V → ℝ ↦
      p.magnetization b q y i) := by
    intro q hq b i
    have hf : Continuous (fun y : V → ℝ ↦ ((b, y) : (Bond V → ℝ) × (V → ℝ))) := by fun_prop
    exact (continuous_apply i).comp ((hmagc q hq).comp hf)
  have hsl2 : ∀ q ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (i j : V),
      Continuous (fun y : V → ℝ ↦ (p.hessian b q y * p.hessian b q y) i j) :=
    fun q hq b i j => (((hsl q hq b).matrix_mul (hsl q hq b))).matrix_elem i j
  have hTrSqC : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
      trSq p s w.1 w.2) :=
    fun s hs => ((hhessc s hs).matrix_mul (hhessc s hs)).matrix_trace
  have hTrHessC : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
      trHess p s w.1 w.2) :=
    fun s hs => (hhessc s hs).matrix_trace
  have hgMeas : ∀ r ∈ Icc (0 : ℝ) 1, Measurable (Function.uncurry (gMag p r)) := by
    intro r hr
    have hc : Continuous (fun w : (Bond V → ℝ) × (V → ℝ) ↦
        ∑ i, p.magnetization w.1 r w.2 i * p.magnetization w.1 r w.2 i) := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact (((continuous_apply i).comp (hmagc r hr)).mul
        ((continuous_apply i).comp (hmagc r hr)))
    exact hc.measurable

  have hgB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, |gMag p r b x| ≤ (Fintype.card V : ℝ) := by
    intro r hr b x
    have hnn : 0 ≤ gMag p r b x := Finset.sum_nonneg fun i _ ↦ by
      show 0 ≤ p.magnetization b r x i * p.magnetization b r x i
      exact mul_self_nonneg _
    rw [abs_of_nonneg hnn]
    calc gMag p r b x ≤ ∑ _i : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm := hMagB r hr b x i
          show p.magnetization b r x i * p.magnetization b r x i ≤ 1
          have h2 := abs_mul_abs_self (p.magnetization b r x i)
          nlinarith [abs_nonneg (p.magnetization b r x i)]
      _ = (Fintype.card V : ℝ) := by simp
  have hHB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x i j, |p.hessian b r x i j| ≤ B :=
    fun r hr b x i j => (hB r hr b x).2 i j
  have hmm : ∀ a : ℝ, |a| ≤ 1 → |a * a| ≤ 1 := fun a ha => by
    rw [abs_mul]; nlinarith [abs_nonneg a]

  have hCHS_meas : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b (i j : V),
      Measurable (fun y : V → ℝ ↦ (p.hessian b s y * p.hessian b s y) i j) :=
    fun s hs b i j => (hsl2 s hs b i j).measurable
  have hcA : ∀ b x (i j : V), ContinuousOn (fun s ↦ conditionalHessianSquare p b 0 x i j s)
      (Icc (0 : ℝ) 1) := fun b x i j => (hCSR 0 h0 b x i j).1

  have hSumSq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b x,
      ∑ i, p.transition b 0 s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i i) =
        p.transition b 0 s x (trSq p s b) := by
    intro s hs b x
    exact (integral_sum_transition (p.transition b 0 s x) (hTL s hs b x)
      (fun i y ↦ (p.hessian b s y * p.hessian b s y) i i)
      ((Fintype.card V : ℝ) * (B * B)) (fun i => hCHS_meas s hs b i i)
      (fun i y => abs_mul_self_entry_le _ B (fun i j => hHB s hs b y i j) i i)).symm

  have P1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, p.transition b 0 r x (gMag p r b) - gMag p 0 b x =
      p.variances.2.1 * ∫ s in (0 : ℝ)..r, p.transition b 0 s x (trSq p s b) := by
    intro r hr b x
    have hIntA : ∀ i j : V, IntervalIntegrable (fun s ↦ conditionalHessianSquare p b 0 x i j s)
        volume 0 r := fun i j => ((hCSR 0 h0 b x i j).2 r hr).1
    have hA : ∀ i : V, p.transition b 0 r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y i)
        - p.magnetization b 0 x i * p.magnetization b 0 x i =
        p.variances.2.1 * ∫ s in (0 : ℝ)..r, conditionalHessianSquare p b 0 x i i s :=
      fun i => (hCMF 0 h0 b x r hr i i).1
    have hsum1 : ∑ i, (p.transition b 0 r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y i)
        - p.magnetization b 0 x i * p.magnetization b 0 x i) =
        p.transition b 0 r x (gMag p r b) - gMag p 0 b x := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact (integral_sum_transition (p.transition b 0 r x) (hTL r hr b x)
          (fun i y ↦ p.magnetization b r y i * p.magnetization b r y i) 1
          (fun i => ((hslm r hr b i).mul (hslm r hr b i)).measurable)
          (fun i y => hmm _ (hMagB r hr b y i))).symm
    have hsum2 : ∑ i, p.variances.2.1 * ∫ s in (0 : ℝ)..r, conditionalHessianSquare p b 0 x i i s =
        p.variances.2.1 * ∫ s in (0 : ℝ)..r, p.transition b 0 s x (trSq p s b) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hIntA i i)]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      exact hSumSq s (uIcc_subset_Icc h0 hr hs) b x
    calc p.transition b 0 r x (gMag p r b) - gMag p 0 b x
        = ∑ i, (p.transition b 0 r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y i)
            - p.magnetization b 0 x i * p.magnetization b 0 x i) := hsum1.symm
      _ = ∑ i, p.variances.2.1 * ∫ s in (0 : ℝ)..r, conditionalHessianSquare p b 0 x i i s :=
          Finset.sum_congr rfl fun i _ => hA i
      _ = _ := hsum2

  have P2 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, p.transition b 0 r x (trHess p r b) -
      Matrix.trace (p.hessian b 0 x) = (-p.variances.2.1) *
        ∫ s in (0 : ℝ)..r, cumulative p.law s * p.transition b 0 s x (trSq p s b) := by
    intro r hr b x
    have hIntC : ∀ i j : V, IntervalIntegrable
        (fun s ↦ cumulative p.law s * conditionalHessianSquare p b 0 x i j s) volume 0 r :=
      fun i j => ((hCSR 0 h0 b x i j).2 r hr).2
    have hB2 : ∀ i : V, p.hessian b 0 x i i = p.transition b 0 r x (fun y ↦ p.hessian b r y i i) +
        p.variances.2.1 * ∫ s in (0 : ℝ)..r,
          cumulative p.law s * conditionalHessianSquare p b 0 x i i s :=
      fun i => (hCMF 0 h0 b x r hr i i).2
    have hsum1 : ∑ i, p.transition b 0 r x (fun y ↦ p.hessian b r y i i) =
        p.transition b 0 r x (trHess p r b) :=
      (integral_sum_transition (p.transition b 0 r x) (hTL r hr b x)
        (fun i y ↦ p.hessian b r y i i) B (fun i => ((hsl r hr b).matrix_elem i i).measurable)
        (fun i y => hHB r hr b y i i)).symm
    have hsum2 : ∑ i, p.variances.2.1 *
        ∫ s in (0 : ℝ)..r, cumulative p.law s * conditionalHessianSquare p b 0 x i i s =
        p.variances.2.1 * ∫ s in (0 : ℝ)..r, cumulative p.law s * p.transition b 0 s x (trSq p s b) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hIntC i i)]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [← Finset.mul_sum]
      congr 1
      exact hSumSq s (uIcc_subset_Icc h0 hr hs) b x
    have htot : Matrix.trace (p.hessian b 0 x) = p.transition b 0 r x (trHess p r b) +
        p.variances.2.1 * ∫ s in (0 : ℝ)..r,
          cumulative p.law s * p.transition b 0 s x (trSq p s b) := by
      rw [show Matrix.trace (p.hessian b 0 x) = ∑ i, p.hessian b 0 x i i from rfl,
        Finset.sum_congr rfl fun i _ => hB2 i, Finset.sum_add_distrib, hsum1, hsum2]
    rw [htot]
    ring

  have hMeanE : ∀ q ∈ Icc (0 : ℝ) 1,
      p.meanOverlap q = p.expectAt q (gMag p q) / (Fintype.card V : ℝ) := by
    intro q hq
    have hfun : (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) = gMag p q := by
      funext b x
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [hMean q hq, hfun]
  have hMeanH : ∀ q : ℝ, p.meanHessianTrace q = p.expectAt q (trHess p q) / (Fintype.card V : ℝ) :=
    fun q => rfl
  have hOS : ∀ s : ℝ, p.overlapSlope s = p.variances.2.1 / (Fintype.card V : ℝ) *
      p.expectAt s (trSq p s) := fun s => rfl
  have hTrB : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, |trHess p r b x| ≤ (Fintype.card V : ℝ) * B :=
    fun r hr b x => abs_trace_le _ B (fun i j => hHB r hr b x i j)
  have hTrMeas : ∀ r ∈ Icc (0 : ℝ) 1, Measurable (Function.uncurry (trHess p r)) :=
    fun r hr => (hTrHessC r hr).measurable

  have hfm : ∀ s ∈ Icc (0 : ℝ) 1, Measurable (Function.uncurry (trSq p s)) :=
    fun s hs => (hTrSqC s hs).measurable
  have hfb : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b y, |trSq p s b y| ≤ C :=
    ⟨(Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (B * B)), fun s hs b y =>
      abs_trace_mul_self_le _ B (fun i j => hHB s hs b y i j)⟩
  have hfc : ∀ b x, ContinuousOn (fun s ↦ p.transition b 0 s x (trSq p s b)) (Icc (0 : ℝ) 1) := by
    intro b x
    have hcs : ContinuousOn (fun s ↦ ∑ i, p.transition b 0 s x
        (fun y ↦ (p.hessian b s y * p.hessian b s y) i i)) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum _ fun i _ ↦ hcA b x i i
    refine hcs.congr fun s hs => ?_
    exact (hSumSq s hs b x).symm
  have hcb : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |cumulative p.law s| ≤ C :=
    ⟨1, fun s _ => abs_le.2 ⟨by linarith [(hCumI s).1], (hCumI s).2⟩⟩
  have hInitR := hInit hK hKA hHist V p hp (fun s ↦ trSq p s) (fun _ ↦ (1 : ℝ)) hfm hfb hfc
    measurable_const ⟨1, fun s _ => by norm_num⟩
  have hInitC := hInit hK hKA hHist V p hp (fun s ↦ trSq p s) (cumulative p.law) hfm hfb hfc
    hMono.measurable hcb
  have hE1 : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun s ↦ p.expectAt s (trSq p s)) volume 0 r :=
    fun r hr => by simpa only [one_mul] using (hInitR r hr).1
  have hIntE : ∀ r ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..r, p.expectAt s (trSq p s) =
      initialExpectation p (fun b x ↦ ∫ s in (0 : ℝ)..r, p.transition b 0 s x (trSq p s b)) :=
    fun r hr => by simpa only [one_mul] using (hInitR r hr).2
  have hC1 : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable
      (fun s ↦ cumulative p.law s * p.expectAt s (trSq p s)) volume 0 r :=
    fun r hr => (hInitC r hr).1
  have hIntEC : ∀ r ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..r, cumulative p.law s * p.expectAt s (trSq p s) =
      initialExpectation p (fun b x ↦ ∫ s in (0 : ℝ)..r,
        cumulative p.law s * p.transition b 0 s x (trSq p s b)) :=
    fun r hr => (hInitC r hr).2

  have hE0 : ∀ F : (Bond V → ℝ) → (V → ℝ) → ℝ, p.expectAt 0 F = initialExpectation p F := by
    intro F
    rw [hHist V p hp 0 h0 F]
    congr 1
    funext b x
    exact hid b x (F b)
  have hExpM : ∀ r ∈ Icc (0 : ℝ) 1, p.expectAt r (gMag p r) - p.expectAt 0 (gMag p 0) =
      p.variances.2.1 * ∫ s in (0 : ℝ)..r, p.expectAt s (trSq p s) := by
    intro r hr
    obtain ⟨hF1, hF2⟩ := hTB r hr (gMag p r) (Fintype.card V : ℝ) (hgMeas r hr) (hgB r hr)
    rw [hEr r hr (gMag p r), hE0 (gMag p 0)]
    calc initialExpectation p (fun b x ↦ p.transition b 0 r x (gMag p r b)) -
          initialExpectation p (gMag p 0)
        = initialExpectation p (fun b x ↦ p.transition b 0 r x (gMag p r b) - gMag p 0 b x) :=
          (initialExpectation_sub p _ (gMag p 0) hF1 _ hF2 (hgMeas 0 h0) _ (hgB 0 h0)).symm
      _ = initialExpectation p (fun b x ↦ p.variances.2.1 *
            ∫ s in (0 : ℝ)..r, p.transition b 0 s x (trSq p s b)) := by
          congr 1
          funext b x
          exact P1 r hr b x
      _ = p.variances.2.1 * initialExpectation p
            (fun b x ↦ ∫ s in (0 : ℝ)..r, p.transition b 0 s x (trSq p s b)) :=
          initialExpectation_const_mul _ _ _
      _ = p.variances.2.1 * ∫ s in (0 : ℝ)..r, p.expectAt s (trSq p s) := by
          rw [hIntE r hr]
  have hExpH : ∀ r ∈ Icc (0 : ℝ) 1, p.expectAt r (trHess p r) - p.expectAt 0 (trHess p 0) =
      (-p.variances.2.1) * ∫ s in (0 : ℝ)..r, cumulative p.law s * p.expectAt s (trSq p s) := by
    intro r hr
    obtain ⟨hF1, hF2⟩ := hTB r hr (trHess p r) ((Fintype.card V : ℝ) * B) (hTrMeas r hr)
      (fun b y => hTrB r hr b y)
    rw [hEr r hr (trHess p r), hE0 (trHess p 0)]
    calc initialExpectation p (fun b x ↦ p.transition b 0 r x (trHess p r b)) -
          initialExpectation p (trHess p 0)
        = initialExpectation p (fun b x ↦ p.transition b 0 r x (trHess p r b) - trHess p 0 b x) :=
          (initialExpectation_sub p _ (trHess p 0) hF1 _ hF2 (hTrMeas 0 h0) _
            (fun b x => hTrB 0 h0 b x)).symm
      _ = initialExpectation p (fun b x ↦ (-p.variances.2.1) *
            ∫ s in (0 : ℝ)..r, cumulative p.law s * p.transition b 0 s x (trSq p s b)) := by
          congr 1
          funext b x
          exact P2 r hr b x
      _ = (-p.variances.2.1) * initialExpectation p
            (fun b x ↦ ∫ s in (0 : ℝ)..r, cumulative p.law s * p.transition b 0 s x (trSq p s b)) :=
          initialExpectation_const_mul _ _ _
      _ = (-p.variances.2.1) * ∫ s in (0 : ℝ)..r, cumulative p.law s * p.expectAt s (trSq p s) := by
          rw [hIntEC r hr]

  have hIntOS : ∀ r : ℝ, ∫ s in (0 : ℝ)..r, p.overlapSlope s =
      p.variances.2.1 / (Fintype.card V : ℝ) * ∫ s in (0 : ℝ)..r, p.expectAt s (trSq p s) := by
    intro r
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (by intro s _; exact hOS s)
  have hIntCOS : ∀ r ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..r, cumulative p.law s * p.overlapSlope s =
      p.variances.2.1 / (Fintype.card V : ℝ) *
        ∫ s in (0 : ℝ)..r, cumulative p.law s * p.expectAt s (trSq p s) := by
    intro r _
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (by intro s _; simp only [hOS]; ring)
  refine ⟨?_, ?_, fun r hr => ⟨?_, ?_⟩⟩
  · have hfun : p.overlapSlope = fun s ↦ p.variances.2.1 / (Fintype.card V : ℝ) *
        p.expectAt s (trSq p s) := funext hOS
    rw [hfun]
    exact (hE1 1 h1).const_mul _
  · have hfun : (fun s ↦ cumulative p.law s * p.overlapSlope s) = fun s ↦
        p.variances.2.1 / (Fintype.card V : ℝ) *
          (cumulative p.law s * p.expectAt s (trSq p s)) :=
      funext fun s => by simp only [hOS]; ring
    rw [hfun]
    exact (hC1 1 h1).const_mul _
  · rw [hIntOS r, hMeanE r hr, hMeanE 0 h0, ← sub_div, hExpM r hr]
    ring
  · rw [hMeanH r, hMeanH 0, ← sub_div, hExpH r hr, hIntCOS r hr]
    ring

end

end SpinGlass.W.GC028
