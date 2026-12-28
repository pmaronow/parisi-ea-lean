-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK045

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
open SpinGlass SpinGlass.BP SpinGlass.BP.GK

variable {V : Type} [Fintype V]

lemma finiteGibbsMean_abs_le (ω : Disorder V) (g : Config V → ℝ) {C : ℝ}
    (hg : ∀ σ, |g σ| ≤ C) : |finiteGibbsMean ω g| ≤ C := by
  unfold finiteGibbsMean
  have hZ : 0 < finitePartition ω := finitePartition_pos ω
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  unfold finitePartition
  calc |∑ σ, Real.exp (finiteExponent ω σ) * g σ|
      ≤ ∑ σ, |Real.exp (finiteExponent ω σ) * g σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (finiteExponent ω σ) * C := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hg σ) (Real.exp_pos _).le
    _ = C * ∑ σ, Real.exp (finiteExponent ω σ) := by rw [← Finset.sum_mul, mul_comm]

lemma continuous_finiteExponent (b : Bond V → ℝ) (σ : Config V) :
    Continuous (fun y : V → ℝ ↦ finiteExponent (Sum.elim b y) σ) := by
  unfold finiteExponent fieldValue
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (continuous_finsetSum _ fun e _ ↦ continuous_const).add
    (continuous_finsetSum _ fun x _ ↦ (continuous_apply x).mul continuous_const)

lemma continuous_finitePartition (b : Bond V → ℝ) :
    Continuous (fun y : V → ℝ ↦ finitePartition (Sum.elim b y)) := by
  unfold finitePartition
  exact continuous_finsetSum _ fun σ _ ↦
    Real.continuous_exp.comp (continuous_finiteExponent b σ)

lemma measurable_gibbsMean_joint {A : Type} [MeasurableSpace A] (b : Bond V → ℝ)
    (G : A → Config V → ℝ) (hG : ∀ σ, Measurable fun a ↦ G a σ) :
    Measurable fun ay : A × (V → ℝ) ↦ finiteGibbsMean (Sum.elim b ay.2) (G ay.1) := by
  unfold finiteGibbsMean
  refine Measurable.div ?_ ((continuous_finitePartition b).measurable.comp measurable_snd)
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact (Real.measurable_exp.comp
    ((continuous_finiteExponent b σ).measurable.comp measurable_snd)).mul
    ((hG σ).comp measurable_fst)

omit [Fintype V] in
lemma measurable_kernel_integral' {A : Type} [MeasurableSpace A] (μ : A → Measure (V → ℝ))
    (hμ : Measurable μ) (hprob : ∀ a, IsProbabilityMeasure (μ a))
    {F : A × (V → ℝ) → ℝ} (hF : Measurable F) :
    Measurable fun a ↦ ∫ y, F (a, y) ∂μ a := by
  let κ : Kernel A (V → ℝ) := ⟨μ, hμ⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hF.stronglyMeasurable).measurable

lemma gridHistory_eq_integral (c : ℝ) (ν : OrderParameter)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 c ν tail f levels bx.2))
    (tail levels : List ℝ) (b : Bond V → ℝ) (x : V → ℝ) (H : (V → ℝ) → ℝ)
    (hH : Measurable H) {C : ℝ} (hHC : ∀ y, |H y| ≤ C) :
    gridHistoryMean b c ν tail H levels x =
      ∫ y, H y ∂(GRID0.transitionLawAlong b c ν tail levels x) :=
  (((hKer tail levels).2 (b, x)).2 H hH ⟨C, hHC⟩).2

lemma trans_eq_integral (P : GRID0.Trial V)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    (q r : ℝ) (b : Bond V → ℝ) (x : V → ℝ) (H : (V → ℝ) → ℝ) (hH : Measurable H) {C : ℝ}
    (hHC : ∀ y, |H y| ≤ C) :
    P.transition b q r x H = ∫ y, H y ∂(P.transitionLaw b q r x) :=
  gridHistory_eq_integral _ _ hKer (P.tailAt r) (P.segment q r) b x H hH hHC

lemma premise_of_kernel (P : GRID0.Trial V)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2)) :
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ P.transitionLaw bx.1 q r bx.2)
      (fun bx ↦ P.transition bx.1 q r bx.2) :=
  fun q _ r _ ↦ hKer (P.tailAt r) (P.segment q r)

lemma continuation_eq_integral (hExp : TrialExpectationsAsKernels) (P : GRID0.Trial V)
    (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (g : Config V → ℝ) :
    P.continuation b r x g =
      ∫ y, finiteGibbsMean (Sum.elim b y) g ∂(P.transitionLaw b r 1 x) :=
  ((hExp V P hP (premise_of_kernel P hKer) r hr).2 b x g)

lemma continuation_abs_le (hExp : TrialExpectationsAsKernels) (P : GRID0.Trial V)
    (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (g : Config V → ℝ)
    {C : ℝ} (hg : ∀ σ, |g σ| ≤ C) : |P.continuation b r x g| ≤ C := by
  rw [continuation_eq_integral hExp P hP hKer hr b x g]
  have : IsProbabilityMeasure (P.transitionLaw b r 1 x) :=
    ((hKer (P.tailAt 1) (P.segment r 1)).2 (b, x)).1
  have h := norm_integral_le_of_norm_le_const (μ := P.transitionLaw b r 1 x) (C := C)
    (f := fun y ↦ finiteGibbsMean (Sum.elim b y) g)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact finiteGibbsMean_abs_le _ g hg)
  simpa [Real.norm_eq_abs] using h

lemma continuation_measurable (hExp : TrialExpectationsAsKernels) (P : GRID0.Trial V)
    (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (hfm : Measurable f) :
    Measurable fun xz : (V → ℝ) × (V → ℝ) ↦
      P.continuation b r xz.2 (fun σ ↦ f (b, xz.1, xz.2, σ)) := by
  have hμ : Measurable fun a : (V → ℝ) × (V → ℝ) ↦ P.transitionLaw b r 1 a.2 :=
    (hKer (P.tailAt 1) (P.segment r 1)).1.comp
      ((measurable_const : Measurable fun _ : (V → ℝ) × (V → ℝ) ↦ b).prodMk measurable_snd)
  have hprob : ∀ a : (V → ℝ) × (V → ℝ), IsProbabilityMeasure (P.transitionLaw b r 1 a.2) :=
    fun a ↦ ((hKer (P.tailAt 1) (P.segment r 1)).2 (b, a.2)).1
  have hG : ∀ σ : Config V, Measurable fun a : (V → ℝ) × (V → ℝ) ↦ f (b, a.1, a.2, σ) :=
    fun σ ↦ hfm.comp ((measurable_const : Measurable fun _ : (V → ℝ) × (V → ℝ) ↦ b).prodMk
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hint := measurable_kernel_integral' (fun a : (V → ℝ) × (V → ℝ) ↦ P.transitionLaw b r 1 a.2)
    hμ hprob (F := fun ay ↦ finiteGibbsMean (Sum.elim b ay.2) (fun σ ↦ f (b, ay.1.1, ay.1.2, σ)))
    (measurable_gibbsMean_joint b (fun (a : (V → ℝ) × (V → ℝ)) σ ↦ f (b, a.1, a.2, σ)) hG)
  have heq : (fun xz : (V → ℝ) × (V → ℝ) ↦ P.continuation b r xz.2 (fun σ ↦ f (b, xz.1, xz.2, σ)))
      = fun a : (V → ℝ) × (V → ℝ) ↦ ∫ y, finiteGibbsMean (Sum.elim b y) (fun σ ↦ f (b, a.1, a.2, σ))
          ∂(P.transitionLaw b r 1 a.2) :=
    funext fun xz ↦ continuation_eq_integral hExp P hP hKer hr b xz.2 _
  rw [heq]
  exact hint

lemma transition_abs_le (P : GRID0.Trial V)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    (q r : ℝ) (b : Bond V → ℝ) (x : V → ℝ) (H : (V → ℝ) → ℝ) (hH : Measurable H) {C : ℝ}
    (hHC : ∀ y, |H y| ≤ C) : |P.transition b q r x H| ≤ C := by
  rw [trans_eq_integral P hKer q r b x H hH hHC]
  have : IsProbabilityMeasure (P.transitionLaw b q r x) :=
    ((hKer (P.tailAt r) (P.segment q r)).2 (b, x)).1
  have h := norm_integral_le_of_norm_le_const (μ := P.transitionLaw b q r x) (C := C) (f := H)
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hHC y)
  simpa [Real.norm_eq_abs] using h

lemma transition_fun_measurable (hExp : TrialExpectationsAsKernels) (P : GRID0.Trial V)
    (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Measurable fun x : V → ℝ ↦
      P.transition b q r x (fun z ↦ P.continuation b r z (fun σ ↦ f (b, x, z, σ))) := by
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have hF := continuation_measurable hExp P hP hKer hr01 b f hfm
  have hμ : Measurable fun x : V → ℝ ↦ P.transitionLaw b q r x :=
    (hKer (P.tailAt r) (P.segment q r)).1.comp
      ((measurable_const : Measurable fun _ : V → ℝ ↦ b).prodMk measurable_id)
  have hprob : ∀ x : V → ℝ, IsProbabilityMeasure (P.transitionLaw b q r x) :=
    fun x ↦ ((hKer (P.tailAt r) (P.segment q r)).2 (b, x)).1
  have hint := measurable_kernel_integral' (fun x : V → ℝ ↦ P.transitionLaw b q r x) hμ hprob
    (F := fun xz ↦ P.continuation b r xz.2 (fun σ ↦ f (b, xz.1, xz.2, σ))) hF
  have heq : (fun x : V → ℝ ↦ P.transition b q r x
      (fun z ↦ P.continuation b r z (fun σ ↦ f (b, x, z, σ))))
      = fun x ↦ ∫ z, P.continuation b r z (fun σ ↦ f (b, x, z, σ)) ∂(P.transitionLaw b q r x) := by
    funext x
    have hHm : Measurable fun z : V → ℝ ↦ P.continuation b r z (fun σ ↦ f (b, x, z, σ)) :=
      hF.comp (measurable_const.prodMk measurable_id :
        Measurable fun z : V → ℝ ↦ (x, z))
    exact trans_eq_integral P hKer q r b x _ hHm
      (fun z ↦ continuation_abs_le hExp P hP hKer hr01 b z _ (fun σ ↦ hC _))
  rw [heq]
  exact hint

lemma head_nonneg {L : List ℝ} (h0 : L.head? = some 0) (hpw : L.Pairwise (· < ·)) :
    ∀ x ∈ L, 0 ≤ x := by
  cases L with
  | nil => simp at h0
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hpw).1 x hx).le

lemma list_prefix_segment (L : List ℝ) (h0 : L.head? = some 0)
    (hpw : L.Pairwise (· < ·)) {q : ℝ} (hq : 0 < q) :
    L.filter (fun s ↦ decide (s < q)) ++ [q] =
      0 :: L.filter (fun t ↦ decide (0 < t ∧ t < q)) ++ [q] := by
  cases L with
  | nil => simp at h0
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ (List.pairwise_cons.mp hpw).1 x hx
    have hfilt : t.filter (fun s ↦ decide (s < q)) =
        t.filter (fun s ↦ decide (0 < s ∧ s < q)) := by
      apply List.filter_congr
      intro x hx
      simp [ht x hx]
    simp [hq, hfilt]

omit [Fintype V] in
lemma prefix_eq_segment (P : GRID0.Trial V) (h0 : P.levels.head? = some 0)
    (hpw : P.levels.Pairwise (· < ·)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    P.levels.filter (fun s ↦ decide (s < q)) ++ [q] = P.segment 0 q := by
  obtain ⟨hq0, _⟩ := hq
  unfold GRID0.Trial.segment
  rcases hq0.eq_or_lt with h | h
  · subst h
    have hnil : P.levels.filter (fun s ↦ decide (s < 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := head_nonneg h0 hpw x hx
      simp only [decide_eq_true_eq, not_lt]
      exact this
    simp only [hnil, ↓reduceIte, List.nil_append]
  · simp only [ne_of_lt h, ↓reduceIte]
    exact list_prefix_segment P.levels h0 hpw h

lemma prefix_integral (P : GRID0.Trial V) (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (H : (V → ℝ) → ℝ)
    (hH : Measurable H) {C : ℝ} (hHC : ∀ y, |H y| ≤ C) :
    gridHistoryMean b P.variances.2.1 P.law (P.tailAt q) H
        (P.levels.filter (fun s ↦ decide (s < q)) ++ [q]) x =
      ∫ y, H y ∂(P.transitionLaw b 0 q x) := by
  rw [prefix_eq_segment P hP.2.2.1 hP.2.2.2.2.1 hq]
  exact gridHistory_eq_integral _ _ hKer _ _ b x H hH hHC

lemma continuation_invariant (hExp : TrialExpectationsAsKernels) (p : GRID0.Trial V)
    (hp : p.Valid) (L : List ℝ)
    (hv : ({ p with levels := L } : GRID0.Trial V).Valid)
    (hL : IsTrialGrid p.law L) (hmem : ∀ s ∈ p.levels, s ∈ L)
    (hStable : TransitionStableUnderRefinement p)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 p.variances.2.1 p.law tail f levels bx.2))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (g : Config V → ℝ) :
    ({ p with levels := L } : GRID0.Trial V).continuation b r x g = p.continuation b r x g := by
  have hr1 : (1 : ℝ) ∈ Icc r 1 := ⟨hr.2, le_rfl⟩
  rw [continuation_eq_integral hExp _ hv hKer hr b x g,
    continuation_eq_integral hExp p hp hKer hr b x g]
  rw [hStable L hL hmem r hr 1 hr1 b x]

lemma transition_invariant (hExp : TrialExpectationsAsKernels) (p : GRID0.Trial V)
    (hp : p.Valid) (L : List ℝ)
    (hv : ({ p with levels := L } : GRID0.Trial V).Valid)
    (hL : IsTrialGrid p.law L) (hmem : ∀ s ∈ p.levels, s ∈ L)
    (hStable : TransitionStableUnderRefinement p)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 p.variances.2.1 p.law tail f levels bx.2))
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (y : V → ℝ) :
    ({ p with levels := L } : GRID0.Trial V).transition b q r y
        (fun z ↦ ({ p with levels := L } : GRID0.Trial V).continuation b r z
          (fun σ ↦ f (b, y, z, σ))) =
      p.transition b q r y (fun z ↦ p.continuation b r z (fun σ ↦ f (b, y, z, σ))) := by
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have hGfun : (fun z ↦ ({ p with levels := L } : GRID0.Trial V).continuation b r z
      (fun σ ↦ f (b, y, z, σ))) = fun z ↦ p.continuation b r z (fun σ ↦ f (b, y, z, σ)) :=
    funext fun z ↦ continuation_invariant hExp p hp L hv hL hmem hStable hKer hr01 b z _
  rw [hGfun]
  have hGm : Measurable fun z : V → ℝ ↦ p.continuation b r z (fun σ ↦ f (b, y, z, σ)) :=
    (continuation_measurable hExp p hp hKer hr01 b f hfm).comp
      (measurable_const.prodMk measurable_id : Measurable fun z : V → ℝ ↦ (y, z))
  have hGb : ∀ z, |p.continuation b r z (fun σ ↦ f (b, y, z, σ))| ≤ C :=
    fun z ↦ continuation_abs_le hExp p hp hKer hr01 b z _ (fun σ ↦ hC _)
  rw [trans_eq_integral ({ p with levels := L } : GRID0.Trial V) hKer q r b y _ hGm hGb]
  have hm : ({ p with levels := L } : GRID0.Trial V).transitionLaw b q r y =
      p.transitionLaw b q r y := hStable L hL hmem q hq r hr b y
  rw [hm, trans_eq_integral p hKer q r b y _ hGm hGb]

lemma transition_fun_abs_le (hExp : TrialExpectationsAsKernels) (P : GRID0.Trial V)
    (hP : P.Valid)
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 P.variances.2.1 P.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 P.variances.2.1 P.law tail f levels bx.2))
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (x : V → ℝ) :
    |P.transition b q r x (fun z ↦ P.continuation b r z (fun σ ↦ f (b, x, z, σ)))| ≤ C := by
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have hF := continuation_measurable hExp P hP hKer hr01 b f hfm
  exact transition_abs_le P hKer q r b x _
    (hF.comp (measurable_const.prodMk measurable_id : Measurable fun z : V → ℝ ↦ (x, z)))
    (fun z ↦ continuation_abs_le hExp P hP hKer hr01 b z _ (fun σ ↦ hC _))

theorem core_main (hExp : TrialExpectationsAsKernels) (hCuts : RecordedPathTwoCuts)
    (p : GRID0.Trial V) (hp : p.Valid) (L : List ℝ)
    (hv : ({ p with levels := L } : GRID0.Trial V).Valid) (hmem : ∀ s ∈ p.levels, s ∈ L)
    (q r : ℝ) (hqL : q ∈ L) (hrL : r ∈ L)
    (hStable : TransitionStableUnderRefinement p)
    (hPath : PathLawIntegrals ({ p with levels := L } : GRID0.Trial V))
    (hKer : ∀ tail levels, IsFieldKernel
      (fun bx : GK.Coefficients V ↦ GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 p.variances.2.1 p.law tail f levels bx.2))
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    (∫ zσ, f (({ p with levels := L } : GRID0.Trial V).rawBonds zσ.1,
        ({ p with levels := L } : GRID0.Trial V).rawField zσ.1 q,
        ({ p with levels := L } : GRID0.Trial V).rawField zσ.1 r, zσ.2)
      ∂({ p with levels := L } : GRID0.Trial V).pathLaw) =
      p.expectAt q (fun b x ↦ p.transition b q r x
        (fun y ↦ p.continuation b r y (fun σ ↦ f (b, x, y, σ)))) := by
  set P : GRID0.Trial V := { p with levels := L } with hPdef
  have hL : IsTrialGrid p.law L := hv.2.2
  have hpw : L.Pairwise (· < ·) := hL.2.2.1
  have h0 : L.head? = some 0 := hL.1
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hqL
  obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hrL
  have hij : i ≤ j := by
    rcases Nat.lt_or_ge j i with hcon | hcon
    · have hlt := (List.pairwise_iff_getElem.mp hpw) j i hj hi hcon
      rw [hiq, hjr] at hlt
      linarith [hr.1]
    · exact hcon
  let F : (Bond V → ℝ) × (Fin L.length → V → ℝ) × Config V → ℝ :=
    fun w ↦ f (w.1, w.2.1 ⟨i, hi⟩, w.2.1 ⟨j, hj⟩, w.2.2)
  have hF : Measurable F := hfm.comp (measurable_fst.prodMk
    (((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))
  have hFC : ∀ w, |F w| ≤ C := fun w ↦ hC _
  have hpath := (hPath F hF ⟨C, hFC⟩).2
  have e1 : P.levels[(⟨i, hi⟩ : Fin P.levels.length)] = q := hiq
  have e2 : P.levels[(⟨j, hj⟩ : Fin P.levels.length)] = r := hjr
  have hLHS : (∫ zσ, f (P.rawBonds zσ.1, P.rawField zσ.1 q, P.rawField zσ.1 r, zσ.2) ∂P.pathLaw) =
      ∫ zσ, F (P.rawBonds zσ.1, (fun j ↦ P.rawField zσ.1 P.levels[j]), zσ.2) ∂P.pathLaw := by
    refine integral_congr_ae (Eventually.of_forall fun zσ ↦ ?_)
    simp only [F]
    rw [e1, e2]
  rw [hLHS, hpath]
  have hpt : ∀ ω : Disorder V,
      recordedPathMean (fun e ↦ ω (Sum.inl e)) P.variances.2.1 P.law L
        (fun ys σ ↦ F ((fun e ↦ ω (Sum.inl e)), ys, σ)) (fieldValue ω) =
      gridHistoryMean (fun e ↦ ω (Sum.inl e)) p.variances.2.1 p.law (p.tailAt q)
        (fun x ↦ p.transition (fun e ↦ ω (Sum.inl e)) q r x
          (fun y ↦ p.continuation (fun e ↦ ω (Sum.inl e)) r y
            (fun σ ↦ f ((fun e ↦ ω (Sum.inl e)), x, y, σ))))
        (p.levels.filter (fun s ↦ s < q) ++ [q]) (fieldValue ω) := by
    intro ω
    have hcut := hCuts V P hv ⟨i, hi⟩ ⟨j, hj⟩ hij (fun e ↦ ω (Sum.inl e)) (fieldValue ω) f
    dsimp only at hcut
    rw [e1, e2] at hcut
    refine hcut.trans ?_
    have hTfun : (fun y ↦ P.transition (fun e ↦ ω (Sum.inl e)) q r y
        (fun z ↦ P.continuation (fun e ↦ ω (Sum.inl e)) r z
          (fun σ ↦ f ((fun e ↦ ω (Sum.inl e)), y, z, σ)))) =
        (fun y ↦ p.transition (fun e ↦ ω (Sum.inl e)) q r y
          (fun z ↦ p.continuation (fun e ↦ ω (Sum.inl e)) r z
            (fun σ ↦ f ((fun e ↦ ω (Sum.inl e)), y, z, σ)))) :=
      funext fun y ↦ transition_invariant hExp p hp L hv hL hmem hStable hKer hq hr
        (fun e ↦ ω (Sum.inl e)) f hfm hC y
    rw [hTfun]
    have hHm := transition_fun_measurable hExp p hp hKer hq hr (fun e ↦ ω (Sum.inl e)) f hfm hC
    have hHb := transition_fun_abs_le hExp p hp hKer hq hr (fun e ↦ ω (Sum.inl e)) f hfm hC
    have hPp := prefix_integral P hv hKer hq (fun e ↦ ω (Sum.inl e)) (fieldValue ω) _ hHm hHb
    have hpp := prefix_integral p hp hKer hq (fun e ↦ ω (Sum.inl e)) (fieldValue ω) _ hHm hHb
    have hm0 : P.transitionLaw (fun e ↦ ω (Sum.inl e)) 0 q (fieldValue ω) =
        p.transitionLaw (fun e ↦ ω (Sum.inl e)) 0 q (fieldValue ω) :=
      hStable L hL hmem 0 ⟨le_rfl, zero_le_one⟩ q hq _ _
    rw [hPp, hm0, hpp]
  unfold GRID0.Trial.expectAt
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact hpt ω

theorem main : SpinGlass.BP.GK.TwoObservationFormula := by
  intro hRefine hExp hCuts V _ p hp hStable hPath hKer q hq r hr f hfm hfb
  obtain ⟨C, hC⟩ := hfb
  have hT : ∀ t ∈ [q, r], t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact hq
    · exact ⟨le_trans hq.1 hr.1, hr.2⟩
  have hv := hRefine V p hp [q, r] hT
  have hmem : ∀ s ∈ p.levels, s ∈ (p.refine [q, r]).levels := by
    intro s hs
    simp [GRID0.Trial.refine, hs]
  have hqL : q ∈ (p.refine [q, r]).levels := by simp [GRID0.Trial.refine]
  have hrL : r ∈ (p.refine [q, r]).levels := by simp [GRID0.Trial.refine]
  exact core_main hExp hCuts p hp (p.refine [q, r]).levels hv hmem q r hqL hrL hStable
    (hPath _ hv.2.2) hKer hq hr f hfm hC

end SpinGlass.W.GK045
