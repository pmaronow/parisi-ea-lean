-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC019

open MeasureTheory Set
open SpinGlass.BP.GRID0 SpinGlass.BP.GC

theorem sq_entry_bound {V : Type} [Fintype V] (H : Matrix V V ℝ) (B : ℝ)
    (hB : ∀ i j, |H i j| ≤ B) (i j : V) :
    |(H * H) i j| ≤ (Fintype.card V : ℝ) * (B * B) := by
  rw [Matrix.mul_apply]
  calc |∑ k, H i k * H k j| ≤ ∑ k, |H i k * H k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : V, B * B := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hB i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hB i k))
    _ = (Fintype.card V : ℝ) * (B * B) := by simp [Finset.sum_const, nsmul_eq_mul]

theorem entry_symm {V : Type} (H : Matrix V V ℝ) (hH : H.IsHermitian) (k j : V) :
    H k j = H j k := by
  have h := hH.apply j k
  simpa using h

theorem transition_const_mul {V : Type} [Fintype V] (p : Trial V)
    (hP1 : ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ b x,
      ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        Integrable f (p.transitionLaw b q r x) ∧ p.transition b q r x f = ∫ y, f y ∂p.transitionLaw b q r x)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc q 1) (b : Bond V → ℝ) (x : V → ℝ)
    (k : ℝ) (h : (V → ℝ) → ℝ) (hm : Measurable h) (hb : ∃ C : ℝ, ∀ y, |h y| ≤ C) :
    p.transition b q s x (fun y ↦ k * h y) = k * p.transition b q s x h := by
  obtain ⟨C, hC⟩ := hb
  have hbk : ∃ C' : ℝ, ∀ y, |k * h y| ≤ C' :=
    ⟨|k| * C, fun y ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg k)⟩
  rw [(hP1 q hq s hs b x _ (hm.const_mul k) hbk).2, (hP1 q hq s hs b x h hm ⟨C, hC⟩).2,
    integral_const_mul]

theorem main : SpinGlass.BP.GC.ConditionalMatrixIncrements := by
  intro hKernel hAction hCDF hProduct hGrid hIntegrate V _ p hp hSpatial hMag hHess hBound hSquare
  obtain ⟨B, hB⟩ := hBound
  obtain ⟨P1, -, -, -, -, -, -, -, P8, -, P10, -, -, -⟩ := hKernel.2.2 V p hp

  have hrefl : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x (f : (V → ℝ) → ℝ), p.transition b q q x f = f x :=
    fun q hq ↦ (hAction hKernel V p hp q hq q ⟨le_rfl, hq.2⟩).2.2 rfl

  have hlin : ∀ q ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc q 1, ∀ b x (k : ℝ) (h : (V → ℝ) → ℝ),
      Measurable h → (∃ C : ℝ, ∀ y, |h y| ≤ C) →
      p.transition b q s x (fun y ↦ k * h y) = k * p.transition b q s x h :=
    fun q hq s hs b x k h hm hb ↦ transition_const_mul p
      (fun q hq r hr b x f hf hbf ↦ (((P1 q hq r hr).2 b x).2 f hf hbf))
      q hq s hs b x k h hm hb

  have hmeas : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b i j,
      Measurable (fun y : V → ℝ ↦ (p.hessian b s y * p.hessian b s y) i j) := by
    intro s hs b i j
    have hc : Continuous (fun y : V → ℝ ↦
        (p.potential b s y, p.magnetization b s y, p.hessian b s y)) :=
      P8.comp_continuous (f := fun y : V → ℝ ↦ (s, b, y)) (by fun_prop)
        fun y ↦ ⟨hs, mem_univ _⟩
    have hH : Continuous (fun y : V → ℝ ↦ p.hessian b s y) := hc.snd.snd
    exact ((hH.matrix_mul hH).matrix_elem i j).measurable
  have hbdd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b i j,
      ∃ C : ℝ, ∀ y : V → ℝ, |(p.hessian b s y * p.hessian b s y) i j| ≤ C :=
    fun s hs b i j ↦ ⟨(Fintype.card V : ℝ) * (B * B), fun y ↦
      sq_entry_bound _ B (fun k l ↦ (hB s hs b y).2 k l) i j⟩
  intro q hq b x r hr i j A c
  have hAdef : ∀ s, A s = p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) :=
    fun s ↦ rfl

  have hcellDer1 : ∀ l u, p.IsCell l u → q ≤ l → ∀ s ∈ Icc l u,
      HasDerivWithinAt (fun v ↦ p.transition b q v x
        (fun y ↦ p.magnetization b v y i * p.magnetization b v y j))
        (p.variances.2.1 * A s) (Icc l u) s := by
    intro l u hcell hql s hs
    have hsq : s ∈ Icc q 1 := ⟨hql.trans hs.1, hs.2.trans hcell.2.2.1⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hsq.1, hsq.2⟩
    have ti : IsTransitionTest l u (fun r y ↦ p.magnetization b r y i)
        (timePartial l u (fun r y ↦ p.magnetization b r y i)) :=
      hSpatial l u hcell b [i] (List.cons_ne_nil _ _)
    have tj : IsTransitionTest l u (fun r y ↦ p.magnetization b r y j)
        (timePartial l u (fun r y ↦ p.magnetization b r y j)) :=
      hSpatial l u hcell b [j] (List.cons_ne_nil _ _)
    obtain ⟨dfg, htp, hgen⟩ : ∃ dfg : ℝ → (V → ℝ) → ℝ,
        IsTransitionTest l u (fun r y ↦ p.magnetization b r y i * p.magnetization b r y j) dfg ∧
        ∀ r ∈ Icc l u, ∀ y,
          p.generator b (cumulative p.law l)
              (fun r y ↦ p.magnetization b r y i * p.magnetization b r y j) dfg r y =
            p.variances.2.1 * (p.hessian b r y * p.hessian b r y) i j := by
      obtain ⟨htp, hgenP⟩ := hProduct V p b l u (cumulative p.law l) _ _ _ _ ti tj
      refine ⟨_, htp, fun r hr y ↦ ?_⟩
      have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨(hcell.1).trans hr.1, hr.2.trans hcell.2.2.1⟩
      rw [hgenP r hr y, hMag l u hcell b i r hr y, hMag l u hcell b j r hr y]
      simp only [mul_zero, zero_add]
      congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      show p.hessian b r y i k * p.hessian b r y j k = p.hessian b r y i k * p.hessian b r y k j
      rw [entry_symm _ (hB r hr0 b y).1 k j]
    have hD := P10 l u hcell q ⟨hq.1, hql.trans_lt hcell.2.1⟩ s
      (by rw [max_eq_right hql]; exact hs) _ _ htp b x
    rw [max_eq_right hql] at hD
    have hval : p.transition b q s x (p.generator b (cumulative p.law l)
        (fun r y ↦ p.magnetization b r y i * p.magnetization b r y j) dfg s) =
        p.variances.2.1 * A s := by
      have hfun : p.generator b (cumulative p.law l)
          (fun r y ↦ p.magnetization b r y i * p.magnetization b r y j) dfg s =
          fun y ↦ p.variances.2.1 * (p.hessian b s y * p.hessian b s y) i j :=
        funext fun y ↦ hgen s hs y
      rw [hfun]
      exact hlin q hq s hsq b x _ _ (hmeas s hsI b i j) (hbdd s hsI b i j)
    rw [hval] at hD
    exact hD

  have hcellDer2 : ∀ l u, p.IsCell l u → q ≤ l → ∀ s ∈ Icc l u,
      HasDerivWithinAt (fun v ↦ p.transition b q v x (fun y ↦ p.hessian b v y i j))
        (-(p.variances.2.1 * cumulative p.law l) * A s) (Icc l u) s := by
    intro l u hcell hql s hs
    have hsq : s ∈ Icc q 1 := ⟨hql.trans hs.1, hs.2.trans hcell.2.2.1⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hsq.1, hsq.2⟩
    have ti : IsTransitionTest l u (fun r y ↦ p.hessian b r y i j)
        (timePartial l u (fun r y ↦ p.hessian b r y i j)) :=
      hSpatial l u hcell b [j, i] (List.cons_ne_nil _ _)
    have hD := P10 l u hcell q ⟨hq.1, hql.trans_lt hcell.2.1⟩ s
      (by rw [max_eq_right hql]; exact hs) _ _ ti b x
    rw [max_eq_right hql] at hD
    have hfun : p.generator b (cumulative p.law l) (fun r y ↦ p.hessian b r y i j)
        (timePartial l u (fun r y ↦ p.hessian b r y i j)) s =
        fun y ↦ (-(p.variances.2.1 * cumulative p.law l)) * (p.hessian b s y * p.hessian b s y) i j :=
      funext fun y ↦ hHess l u hcell b i j s hs y
    have hval : p.transition b q s x (p.generator b (cumulative p.law l)
        (fun r y ↦ p.hessian b r y i j) (timePartial l u (fun r y ↦ p.hessian b r y i j)) s) =
        -(p.variances.2.1 * cumulative p.law l) * A s := by
      rw [hfun]
      exact hlin q hq s hsq b x _ _ (hmeas s hsI b i j) (hbdd s hsI b i j)
    rw [hval] at hD
    exact hD

  have hpart1 : p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y j) -
      p.magnetization b q x i * p.magnetization b q x j =
      p.variances.2.1 * ∫ s in q..r, A s := by
    have hint : IntervalIntegrable (fun s ↦ p.variances.2.1 * A s) volume q r :=
      ((hSquare q hq b x i j).2 r hr).1.const_mul _
    have hF := hIntegrate hGrid V p q hq r hr
      (fun v ↦ p.transition b q v x (fun y ↦ p.magnetization b v y i * p.magnetization b v y j))
      (fun s ↦ p.variances.2.1 * A s) (fun _ s ↦ p.variances.2.1 * A s) hint
      (fun l u hcell hql _ ↦ ⟨fun s hs ↦ hcellDer1 l u hcell hql s hs,
        Filter.Eventually.of_forall fun _ ↦ rfl⟩)
    have hFq := hrefl q hq b x (fun y ↦ p.magnetization b q y i * p.magnetization b q y j)
    rw [intervalIntegral.integral_const_mul] at hF
    linarith

  have hpart2 : p.hessian b q x i j = p.transition b q r x (fun y ↦ p.hessian b r y i j) +
      p.variances.2.1 * ∫ s in q..r, cumulative p.law s * A s := by
    have hint : IntervalIntegrable (fun s ↦ -(p.variances.2.1 * (cumulative p.law s * A s)))
        volume q r :=
      (((hSquare q hq b x i j).2 r hr).2.const_mul _).neg
    have hcells : ∀ l u, p.IsCell l u → q ≤ l → u ≤ r →
        (∀ s ∈ Icc l u, HasDerivWithinAt
          (fun v ↦ p.transition b q v x (fun y ↦ p.hessian b v y i j))
          (-(p.variances.2.1 * cumulative p.law l) * A s) (Icc l u) s) ∧
        (∀ᵐ s ∂volume.restrict (Ioc l u),
          -(p.variances.2.1 * (cumulative p.law s * A s)) =
            -(p.variances.2.1 * cumulative p.law l) * A s) := by
      intro l u hcell hql _
      refine ⟨fun s hs ↦ hcellDer2 l u hcell hql s hs, ?_⟩
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u := Measure.ae_ne volume u
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hsI hsu
      have hsIco : s ∈ Ico l u := ⟨hsI.1.le, lt_of_le_of_ne hsI.2 hsu⟩
      rw [(hCDF V p hp).2.2 l u hcell s hsIco]
      ring
    have hF := hIntegrate hGrid V p q hq r hr
      (fun v ↦ p.transition b q v x (fun y ↦ p.hessian b v y i j))
      (fun s ↦ -(p.variances.2.1 * (cumulative p.law s * A s)))
      (fun l s ↦ -(p.variances.2.1 * cumulative p.law l) * A s) hint hcells
    have hFq := hrefl q hq b x (fun y ↦ p.hessian b q y i j)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hF
    linarith
  exact ⟨hpart1, hpart2⟩

end SpinGlass.W.GC019
