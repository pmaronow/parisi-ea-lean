-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS012

open MeasureTheory Set SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped BigOperators Classical

noncomputable section

variable {V : Type} [Fintype V]

theorem transition_eq_integral (hK : GridKernel) (p : Trial V) (hp : p.Valid) {q r : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ) (x : V → ℝ)
    (f : (V → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    Integrable f (p.transitionLaw b q r x) ∧
      p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x) := by
  obtain ⟨hTrans, -, -, -, -, -, -, -, -, -⟩ := (hK.2.2 V p hp)
  exact (((hTrans q hq r hr).2 b x).2 f hf ⟨C, hC⟩)

theorem transition_sum (hK : GridKernel) (p : Trial V) (hp : p.Valid) {q r : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ) (x : V → ℝ)
    (g : V → (V → ℝ) → ℝ) (hg : ∀ i, Measurable (g i)) (hgb : ∀ i y, |g i y| ≤ 1) :
    p.transition b q r x (fun y ↦ ∑ i, g i y) = ∑ i, p.transition b q r x (g i) := by
  have hint : ∀ i, Integrable (g i) (p.transitionLaw b q r x) := fun i ↦
    (transition_eq_integral hK p hp hq hr b x (g i) (hg i) 1 (hgb i ·)).1
  have hmeas : Measurable (fun y ↦ ∑ i, g i y) :=
    Finset.measurable_sum _ (fun i _ ↦ hg i)
  have hbd : ∀ y, |∑ i, g i y| ≤ (Fintype.card V : ℝ) := by
    intro y
    calc |∑ i, g i y| ≤ ∑ i, |g i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hgb i y
      _ = (Fintype.card V : ℝ) := by simp
  rw [(transition_eq_integral hK p hp hq hr b x _ hmeas _ hbd).2,
    integral_finsetSum _ (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(transition_eq_integral hK p hp hq hr b x (g i) (hg i) 1 (hgb i ·)).2]

theorem sum_sq_bounds (m : V → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    0 ≤ ∑ i, (m i) ^ 2 ∧ ∑ i, (m i) ^ 2 ≤ (Fintype.card V : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg _, ?_⟩
  calc ∑ i, (m i) ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hm i)
    _ = (Fintype.card V : ℝ) := by simp

theorem magnetization_bound (hK : GridKernel) (p : Trial V) (hp : p.Valid) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) (i : V) :
    |p.magnetization b q x i| ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, -, hMagBd, -, -⟩ := (hK.2.2 V p hp)
  exact hMagBd q hq b x i

theorem magnetization_continuous (hK : GridKernel) (p : Trial V) (hp : p.Valid) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (i : V) :
    Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.magnetization z.1 r z.2 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hTrip, -⟩ := (hK.2.2 V p hp)
  have hMag : ContinuousOn
      (fun z : ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦ p.magnetization z.2.1 z.1 z.2.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := hTrip.snd.fst
  have hc : Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.magnetization z.1 r z.2) :=
    hMag.comp_continuous (f := fun z : (Bond V → ℝ) × (V → ℝ) ↦ (r, z))
      (continuous_const.prodMk continuous_id) (fun z ↦ Set.mk_mem_prod hr (mem_univ _))
  exact (continuous_apply i).comp hc

theorem sumSq_continuous (hK : GridKernel) (p : Trial V) (hp : p.Valid) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ ∑ i, (p.magnetization z.1 r z.2 i) ^ 2) :=
  continuous_finsetSum _ fun i _ ↦ (magnetization_continuous hK p hp hr i).pow 2

theorem sumSq_abs_le_at (hK : GridKernel) (p : Trial V) (hp : p.Valid) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (y : V → ℝ) :
    |∑ i, (p.magnetization b r y i) ^ 2| ≤ (Fintype.card V : ℝ) := by
  obtain ⟨h0, h1⟩ := sum_sq_bounds (fun i ↦ p.magnetization b r y i)
    (fun i ↦ magnetization_bound hK p hp hr b y i)
  rw [abs_of_nonneg h0]
  exact h1

theorem cgE_measurable_fixed (hK : GridKernel) (hBTT : BoundedTransitionTest) (p : Trial V)
    (hp : p.Valid) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) :
    Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      p.transition z.1 q r z.2 (fun y ↦ ∑ i, (p.magnetization z.1 r y i) ^ 2)) := by
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hr.1, hr.2⟩
  have hf : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ ∑ i, (p.magnetization z.1 r z.2 i) ^ 2) :=
    (sumSq_continuous hK p hp hr01).measurable
  exact ((hBTT hK V p hp q hq r hr _ hf (Fintype.card V : ℝ)
    (fun z ↦ sumSq_abs_le_at hK p hp hr01 z.1 z.2)).1)

theorem diag_increment (hK : GridKernel) (hCov : GridCovariance) (p : Trial V) (hp : p.Valid)
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ) (x : V → ℝ) (i : V) :
    IntervalIntegrable
        (fun t ↦ p.transition b q t x (fun y ↦ (p.hessian b t y * p.hessian b t y) i i))
        volume q r ∧
      p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y i) -
          p.magnetization b q x i * p.magnetization b q x i =
        p.variances.2.1 *
          ∫ t in q..r, p.transition b q t x (fun y ↦ (p.hessian b t y * p.hessian b t y) i i) := by
  have h := (hCov hK V p hp).1 q hq b x
  dsimp only at h
  have h' := h.2.2.2.2.2.2 r hr i i
  exact ⟨h'.1, h'.2.2.2.1⟩

theorem increment (hK : GridKernel) (hCov : GridCovariance) (p : Trial V) (hp : p.Valid)
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ) (x : V → ℝ) :
    p.transition b q r x (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2) =
      ∑ i, p.magnetization b q x i * p.magnetization b q x i +
        p.variances.2.1 * ∫ t in q..r,
          ∑ i, p.transition b q t x (fun y ↦ (p.hessian b t y * p.hessian b t y) i i) := by
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hr.1, hr.2⟩
  have hq01 : q ∈ Icc (0 : ℝ) 1 := hq
  have hcont_i : ∀ i, Continuous (fun y : V → ℝ ↦ p.magnetization b r y i) := fun i ↦
    (magnetization_continuous hK p hp hr01 i).comp (continuous_const.prodMk continuous_id)
  have hg : ∀ i, Measurable (fun y : V → ℝ ↦ p.magnetization b r y i * p.magnetization b r y i) :=
    fun i ↦ ((hcont_i i).mul (hcont_i i)).measurable
  have hgb : ∀ i (y : V → ℝ), |p.magnetization b r y i * p.magnetization b r y i| ≤ 1 :=
    fun i y ↦ by
      rw [abs_mul]
      exact (mul_le_mul (magnetization_bound hK p hp hr01 b y i)
        (magnetization_bound hK p hp hr01 b y i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsq : (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2) =
      fun y ↦ ∑ i, p.magnetization b r y i * p.magnetization b r y i :=
    funext fun y ↦ Finset.sum_congr rfl fun i _ ↦ sq _
  have hsplit := transition_sum hK p hp hq hr b x
    (fun i y ↦ p.magnetization b r y i * p.magnetization b r y i) hg hgb
  rw [hsq, hsplit, intervalIntegral.integral_finsetSum
    (fun i _ ↦ (diag_increment hK hCov p hp hq hr b x i).1), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (diag_increment hK hCov p hp hq hr b x i).2
  linarith

theorem timeContinuous (hK : GridKernel) (hCov : GridCovariance) (p : Trial V) (hp : p.Valid)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) :
    ContinuousOn (fun r ↦ p.transition b q r x (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2))
      (Icc q 1) := by
  have hq1 : q ≤ 1 := hq.2
  have hint : IntervalIntegrable
      (fun s ↦ ∑ i, p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i i))
      volume q 1 := by
    have h := IntervalIntegrable.sum (μ := volume) (a := q) (b := 1) (Finset.univ : Finset V)
      (f := fun i t ↦ p.transition b q t x (fun y ↦ (p.hessian b t y * p.hessian b t y) i i))
      (fun i _ ↦ (diag_increment hK hCov p hp hq (show (1 : ℝ) ∈ Icc q 1 from ⟨hq1, le_rfl⟩)
        b x i).1)
    simpa only [Finset.sum_fn] using h
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hq1] at hprim
  have hcont : ContinuousOn (fun r ↦
      ∑ i, p.magnetization b q x i * p.magnetization b q x i + p.variances.2.1 *
        ∫ t in q..r, ∑ i, p.transition b q t x (fun y ↦ (p.hessian b t y * p.hessian b t y) i i))
      (Icc q 1) :=
    continuousOn_const.add (continuousOn_const.mul hprim)
  exact hcont.congr fun r hr ↦ increment hK hCov p hp hq hr b x

theorem cgE_measurable (hK : GridKernel) (hCov : GridCovariance) (hBTT : BoundedTransitionTest)
    (p : Trial V) (hp : p.Valid) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    Measurable (fun z : Icc q 1 × ((Bond V → ℝ) × (V → ℝ)) ↦
      p.transition z.2.1 q z.1 z.2.2 (fun y ↦ ∑ i, (p.magnetization z.2.1 z.1 y i) ^ 2)) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (r : Icc q 1) (z : (Bond V → ℝ) × (V → ℝ)) ↦
      p.transition z.1 q r z.2 (fun y ↦ ∑ i, (p.magnetization z.1 r y i) ^ 2)) ?_ ?_
  · intro z
    exact continuousOn_iff_continuous_domRestrict.mp (timeContinuous hK hCov p hp hq z.1 z.2)
  · intro r
    exact cgE_measurable_fixed hK hBTT p hp hq r.2

theorem main : SpinGlass.BP.GS.ConditionalGradientEnergy := by
  intro hK hCov hBTT V _ p hp q hq
  refine ⟨cgE_measurable hK hCov hBTT p hp hq, fun b x ↦ timeContinuous hK hCov p hp hq b x, ?_⟩
  intro r hr b x
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hr.1, hr.2⟩
  have hcont_y : Continuous (fun y : V → ℝ ↦ ∑ i, (p.magnetization b r y i) ^ 2) :=
    (sumSq_continuous hK p hp hr01).comp (continuous_const.prodMk continuous_id)
  have hbd := (hBTT hK V p hp q hq r hr _ (sumSq_continuous hK p hp hr01).measurable
    (Fintype.card V : ℝ) (fun z ↦ sumSq_abs_le_at hK p hp hr01 z.1 z.2)).2 (b, x)
  have hnn : 0 ≤ p.transition b q r x (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2) := by
    rw [(transition_eq_integral hK p hp hq hr b x _ hcont_y.measurable _
      (sumSq_abs_le_at hK p hp hr01 b)).2]
    exact integral_nonneg fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact ⟨hnn, (abs_le.mp hbd).2⟩

end

end SpinGlass.W.GS012
end
