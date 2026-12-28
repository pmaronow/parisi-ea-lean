-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC026

open MeasureTheory Filter Topology Set
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GC

noncomputable section

def ResidualDiagonalSquareMeasurable : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ r ∈ Icc (0 : ℝ) 1, ∀ i : V,
    Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
      (p.hessian bx.1 r bx.2 * p.hessian bx.1 r bx.2) i i)

lemma diagonalSquareMeasurable_of_gridKernel (hG : GridKernel) :
    ResidualDiagonalSquareMeasurable := by
  intro V inst p hp r hr i
  obtain ⟨_, _, _, _, _, _, _, _, hcont, _, _, _, _, _⟩ := hG.2.2 V p hp
  have hpair : Continuous (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ (r, bx)) := by fun_prop
  have hcont' : Continuous (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
      (p.potential bx.1 r bx.2, p.magnetization bx.1 r bx.2,
        p.hessian bx.1 r bx.2)) :=
    hcont.comp_continuous hpair (fun bx ↦ ⟨hr, mem_univ bx⟩)
  have hH : Continuous (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.hessian bx.1 r bx.2) :=
    (continuous_snd.comp continuous_snd).comp hcont'
  exact ((hH.matrix_mul hH).matrix_elem i i).measurable

lemma trace_mul_self_nonneg {V : Type} [Fintype V] (H : Matrix V V ℝ) (hH : H.IsHermitian) :
    0 ≤ Matrix.trace (H * H) := by
  unfold Matrix.trace
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  have h : H j i = H i j := by simpa using congrFun (congrFun hH.eq i) j
  rw [h]
  exact mul_self_nonneg _

lemma abs_diag_mul_self_le {V : Type} [Fintype V] (H : Matrix V V ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hH : ∀ i j, |H i j| ≤ B) (i : V) :
    |(H * H) i i| ≤ (Fintype.card V : ℝ) * (B * B) := by
  rw [Matrix.mul_apply]
  calc |∑ j, H i j * H j i| ≤ ∑ j, |H i j * H j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : V, B * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hH _ _) (hH _ _) (abs_nonneg _) hB0
    _ = (Fintype.card V : ℝ) * (B * B) := by simp [Finset.sum_const, nsmul_eq_mul]

lemma gridHistoryMean_nonneg {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (tail : List ℝ) (f : (V → ℝ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∀ (L : List ℝ) (y : V → ℝ), 0 ≤ gridHistoryMean bonds c ν tail f L y := by
  intro L
  induction L with
  | nil => intro y; simpa [gridHistoryMean] using hf y
  | cons q L ih =>
    cases L with
    | nil => intro y; simpa [gridHistoryMean] using hf y
    | cons r earlier =>
      intro y
      unfold gridHistoryMean tiltedGridStep gridHeat
      exact integral_nonneg fun z => mul_nonneg (Real.exp_nonneg _) (ih _)

lemma expectAt_nonneg {V : Type} [Fintype V] (p : Trial V) (q : ℝ)
    (f : (Bond V → ℝ) → (V → ℝ) → ℝ) (hf : ∀ b y, 0 ≤ f b y) : 0 ≤ p.expectAt q f := by
  unfold Trial.expectAt
  refine integral_nonneg fun ω => ?_
  exact gridHistoryMean_nonneg _ _ _ _ _ (hf (fun e ↦ ω (Sum.inl e))) _ _

lemma overlapSlope_nonneg {V : Type} [Fintype V] (p : Trial V) (hp : p.Valid)
    (hH : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, (p.hessian b r x).IsHermitian)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ p.overlapSlope r := by
  unfold Trial.overlapSlope
  refine mul_nonneg (div_nonneg hp.2.1.2.1 (Nat.cast_nonneg _)) ?_
  exact expectAt_nonneg p r _ fun b x => trace_mul_self_nonneg _ (hH r hr b x)

lemma continuousOn_overlapSlope_of_residual (hR : ResidualDiagonalSquareMeasurable)
    (hG : GridKernel) (hA : KernelAction) (hHist : HistoryExpectation)
    {V : Type} [Fintype V] (p : Trial V) (hp : p.Valid) (hB : BoundedSymmetricHessian p)
    (hC : ConditionalSquareRegularity p) : ContinuousOn p.overlapSlope (Icc (0 : ℝ) 1) := by
  obtain ⟨B, hBd⟩ := hB
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hp.1; omega)
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (abs_nonneg _).trans ((hBd 0 ⟨le_rfl, zero_le_one⟩ (fun _ => 0) (fun _ => 0)).2 i i)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

  let fD : ℝ → V → (Bond V → ℝ) → (V → ℝ) → ℝ := fun r i b y ↦
    (p.hessian b r y * p.hessian b r y) i i
  let Kd : ℝ := (Fintype.card V : ℝ) * (B * B)
  have hfD_bound : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i b y, |fD r i b y| ≤ Kd :=
    fun r hr i b y => abs_diag_mul_self_le _ B hB0 (fun i j => (hBd r hr b y).2 i j) i

  have hcHS_bound : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i b x, |p.transition b 0 r x (fD r i b)| ≤ Kd := by
    intro r hr i b x
    exact ((hA hG V p hp 0 h0 r hr).1 (fD r i) Kd (hR V p hp r hr i)
      (fun b y => hfD_bound r hr i b y)).2 b x

  have hfi : ∀ r ∈ Icc (0 : ℝ) 1, ∀ i b, Measurable (fun y : V → ℝ ↦ fD r i b y) := by
    intro r hr i b
    have hm := (hR V p hp r hr i).comp (measurable_const.prodMk measurable_id :
      Measurable fun y : V → ℝ => ((b, y) : (Bond V → ℝ) × (V → ℝ)))
    exact hm
  have hsum_meas : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b, Measurable (fun y : V → ℝ ↦ ∑ i, fD r i b y) :=
    fun r hr b => Finset.measurable_sum _ fun i _ => hfi r hr i b

  have hsplit : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x,
      p.transition b 0 r x (fun y ↦ ∑ i, fD r i b y) = ∑ i, p.transition b 0 r x (fD r i b) := by
    intro r hr b x
    have hT := (((hG.2.2 V p hp).1 0 h0 r hr).2 b x).2
    have hbs : ∃ C : ℝ, ∀ y, |∑ i, fD r i b y| ≤ C :=
      ⟨∑ _i : V, Kd, fun y => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hfD_bound r hr i b y)⟩
    rw [(hT _ (hsum_meas r hr b) hbs).2, MeasureTheory.integral_finsetSum _ fun i _ =>
      (hT _ (hfi r hr i b) ⟨Kd, fun y => hfD_bound r hr i b y⟩).1]
    exact Finset.sum_congr rfl fun i _ =>
      (hT _ (hfi r hr i b) ⟨Kd, fun y => hfD_bound r hr i b y⟩).2.symm

  have hpt : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ω : Disorder V,
      p.transition (fun e ↦ ω (Sum.inl e)) 0 r (fieldValue ω)
        (fun y ↦ Matrix.trace (p.hessian (fun e ↦ ω (Sum.inl e)) r y *
          p.hessian (fun e ↦ ω (Sum.inl e)) r y))
      = ∑ i, conditionalHessianSquare p (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω) i i r := by
    intro r hr ω
    have htr : (fun y ↦ Matrix.trace (p.hessian (fun e ↦ ω (Sum.inl e)) r y *
        p.hessian (fun e ↦ ω (Sum.inl e)) r y))
        = fun y ↦ ∑ i, fD r i (fun e ↦ ω (Sum.inl e)) y := rfl
    rw [htr, hsplit r hr]
    rfl

  let μ := gridDisorderLaw p.variances.1 p.variances.2.2
  have hμ : IsProbabilityMeasure μ := by
    unfold μ gridDisorderLaw
    infer_instance
  let F : ℝ → Disorder V → ℝ := fun r ω ↦
    ∑ i, conditionalHessianSquare p (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω) i i r
  let G : ℝ → ℝ := fun r ↦ ∫ ω, F r ω ∂μ
  have hslope : ∀ r ∈ Icc (0 : ℝ) 1, p.overlapSlope r = p.variances.2.1 / Fintype.card V * G r := by
    intro r hr
    unfold Trial.overlapSlope
    congr 1
    rw [hHist V p hp r hr]
    unfold initialExpectation
    exact integral_congr_ae (ae_of_all _ fun ω => hpt r hr ω)

  have hpair : Measurable (fun ω : Disorder V ↦
      ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)) :=
    (measurable_pi_iff.2 fun e => measurable_pi_apply (Sum.inl e)).prodMk
      (measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inr i))
  have hF_meas : ∀ r ∈ Icc (0 : ℝ) 1, Measurable (F r) := fun r hr =>
    Finset.measurable_sum _ fun i _ =>
      ((hA hG V p hp 0 h0 r hr).1 (fD r i) Kd (hR V p hp r hr i)
        (fun b y => hfD_bound r hr i b y)).1.comp hpair

  have hGcont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    intro r0 hr0
    have hbnd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ω, ‖F r ω‖ ≤ (Fintype.card V : ℝ) * Kd := by
      intro r hr ω
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |conditionalHessianSquare p (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω) i i r|
          ≤ ∑ _i : V, Kd := Finset.sum_le_sum fun i _ => hcHS_bound r hr i _ _
        _ = (Fintype.card V : ℝ) * Kd := by simp [Finset.sum_const, nsmul_eq_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Fintype.card V : ℝ) * Kd)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hF_meas r hr).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ae_of_all _ fun ω => hbnd r hr ω
    · refine ae_of_all _ fun ω => ?_
      exact tendsto_finsetSum _ fun i _ =>
        ((hC 0 h0 _ _ i i).1 r0 hr0).tendsto
  have hEq : EqOn p.overlapSlope (fun r ↦ p.variances.2.1 / Fintype.card V * G r)
      (Icc (0 : ℝ) 1) := fun r hr => hslope r hr
  exact (continuousOn_const.mul hGcont).congr hEq

theorem averagedHessianSquare_of_residual (hR : ResidualDiagonalSquareMeasurable) :
    SpinGlass.BP.GC.AveragedHessianSquare := by
  unfold SpinGlass.BP.GC.AveragedHessianSquare
  intro hG hA hHist V _ p hp hB hC
  have hH : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, (p.hessian b r x).IsHermitian :=
    fun r hr b x => (hB.choose_spec r hr b x).1
  exact ⟨continuousOn_overlapSlope_of_residual hR hG hA hHist p hp hB hC,
    fun r hr => overlapSlope_nonneg p hp hH r hr⟩

theorem main : SpinGlass.BP.GC.AveragedHessianSquare := by
  intro hG hA hHist V inst p hp hB hC
  exact averagedHessianSquare_of_residual (diagonalSquareMeasurable_of_gridKernel hG) hG hA hHist
    V p hp hB hC

end

end SpinGlass.W.GC026
