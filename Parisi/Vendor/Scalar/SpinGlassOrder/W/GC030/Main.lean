-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC030

open MeasureTheory Set SpinGlass.BP.GRID0 SpinGlass.BP.GC
open scoped BigOperators Classical

theorem main : SpinGlass.BP.GC.TerminalTrace := by
  intro hGrid hKA hHist hTD V _ p hp hCov hOverlap
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hp.1)
  have hN : (Fintype.card V : ℝ) ≠ 0 := hcard.ne'
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := hcard.le
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

  have hH : ∀ b y, p.hessian b 1 y = p.covariance b 1 y := fun b y ↦ (hTD V p hp b y).2
  have hTrace : ∀ b y, ∑ i, (p.magnetization b 1 y i) ^ 2
      = (Fintype.card V : ℝ) - Matrix.trace (p.hessian b 1 y) := by
    intro b y
    rw [hH, hCov.trace 1 h1 b y]
    simp only [(hTD V p hp b y).1]
    ring

  have hFm : Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ Matrix.trace (p.hessian bx.1 1 bx.2)) := by
    have : (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ Matrix.trace (p.hessian bx.1 1 bx.2)) =
        fun bx ↦ ∑ i, p.covariance bx.1 1 bx.2 i i := by
      funext bx
      rw [hH]
      rfl
    rw [this]
    exact Finset.measurable_sum _ (fun i _ ↦ hCov.measurable 1 h1 i i)
  have hFb : ∀ b y, |Matrix.trace (p.hessian b 1 y)| ≤ 2 * (Fintype.card V : ℝ) := by
    intro b y
    rw [hH]
    unfold Matrix.trace
    calc |∑ i, p.covariance b 1 y i i| ≤ ∑ i, |p.covariance b 1 y i i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V, (2 : ℝ) := Finset.sum_le_sum (fun i _ ↦ hCov.bounded 1 h1 b y i i)
      _ = 2 * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

  have hKAF := (hKA hGrid V p hp 0 h0 1 h1).1 (fun b y ↦ Matrix.trace (p.hessian b 1 y))
    (2 * (Fintype.card V : ℝ)) hFm hFb

  have hkern := (hGrid.2.2 V p hp).1 0 h0 1 h1
  have hprob : ∀ b x, IsProbabilityMeasure (p.transitionLaw b 0 1 x) := fun b x ↦ (hkern.2 b x).1
  have hrep : ∀ b x (f : (V → ℝ) → ℝ), Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b 0 1 x) ∧
        p.transition b 0 1 x f = ∫ y, f y ∂p.transitionLaw b 0 1 x :=
    fun b x f hf hb ↦ (hkern.2 b x).2 f hf hb

  have hGtr : ∀ b x, p.transition b 0 1 x (fun y ↦ ∑ i, (p.magnetization b 1 y i) ^ 2)
      = (Fintype.card V : ℝ) - p.transition b 0 1 x (fun y ↦ Matrix.trace (p.hessian b 1 y)) := by
    intro b x
    have := hprob b x
    have hfun : (fun y ↦ ∑ i, (p.magnetization b 1 y i) ^ 2)
        = fun y ↦ (Fintype.card V : ℝ) - Matrix.trace (p.hessian b 1 y) :=
      funext fun y ↦ hTrace b y
    have hmF : Measurable (fun y ↦ Matrix.trace (p.hessian b 1 y)) :=
      Measurable.of_uncurry_left (f := fun b y ↦ Matrix.trace (p.hessian b 1 y)) hFm (x := b)
    have hbF : ∃ C : ℝ, ∀ y, |Matrix.trace (p.hessian b 1 y)| ≤ C := ⟨_, hFb b⟩
    have hmN : Measurable (fun y ↦ (Fintype.card V : ℝ) - Matrix.trace (p.hessian b 1 y)) :=
      measurable_const.sub hmF
    have hbN : ∃ C : ℝ, ∀ y, |(Fintype.card V : ℝ) - Matrix.trace (p.hessian b 1 y)| ≤ C := by
      refine ⟨3 * (Fintype.card V : ℝ), fun y ↦ ?_⟩
      have := hFb b y
      rw [abs_le] at this ⊢
      constructor <;> linarith
    obtain ⟨hintF, hvalF⟩ := hrep b x _ hmF hbF
    obtain ⟨-, hvalN⟩ := hrep b x _ hmN hbN
    rw [hfun, hvalN, hvalF, integral_sub (integrable_const _) hintF]
    simp

  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Bond V → ℝ) → (V → ℝ) → ℝ,
      ∀ b x, Φ b x = p.transition b 0 1 x (fun y ↦ Matrix.trace (p.hessian b 1 y)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hΦb : ∀ b x, |Φ b x| ≤ 2 * (Fintype.card V : ℝ) := fun b x ↦ by
    rw [hΦ]
    exact hKAF.2 b x
  have hΦm : Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ Φ bx.1 bx.2) := by
    have : (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ Φ bx.1 bx.2) =
        fun bx ↦ p.transition bx.1 0 1 bx.2 (fun y ↦ Matrix.trace (p.hessian bx.1 1 y)) :=
      funext fun bx ↦ hΦ bx.1 bx.2
    rw [this]
    exact hKAF.1
  have hω : Measurable (fun ω : Disorder V ↦ ((fun e : Bond V ↦ ω (Sum.inl e)), fieldValue ω)) :=
    Measurable.prodMk
      (measurable_pi_iff.mpr (fun e ↦ measurable_pi_apply (Sum.inl e)))
      (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (Sum.inr i)))

  have hprobD : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw
    infer_instance
  have hIntΦ : Integrable (fun ω : Disorder V ↦ Φ (fun e ↦ ω (Sum.inl e)) (fieldValue ω))
      (gridDisorderLaw p.variances.1 p.variances.2.2) :=
    Integrable.of_bound (hΦm.comp hω).aestronglyMeasurable (2 * (Fintype.card V : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by
        have := hΦb (fun e ↦ ω (Sum.inl e)) (fieldValue ω)
        simpa using this)
  have hInitSub : initialExpectation p (fun b x ↦ (Fintype.card V : ℝ) - Φ b x)
      = (Fintype.card V : ℝ) - initialExpectation p Φ := by
    unfold initialExpectation
    rw [integral_sub (integrable_const _) hIntΦ]
    simp

  have hEF : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x)) = initialExpectation p Φ := by
    calc p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x))
        = initialExpectation p (fun b x ↦ p.transition b 0 1 x
            (fun y ↦ Matrix.trace (p.hessian b 1 y))) :=
          hHist V p hp 1 h1 (fun b x ↦ Matrix.trace (p.hessian b 1 x))
      _ = initialExpectation p Φ := by
          congr 1
          funext b x
          exact (hΦ b x).symm
  have hEG : p.expectAt 1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2)
      = (Fintype.card V : ℝ) - initialExpectation p Φ := by
    calc p.expectAt 1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2)
        = initialExpectation p (fun b x ↦ p.transition b 0 1 x
            (fun y ↦ ∑ i, (p.magnetization b 1 y i) ^ 2)) :=
          hHist V p hp 1 h1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2)
      _ = initialExpectation p (fun b x ↦ (Fintype.card V : ℝ) - Φ b x) := by
          congr 1
          funext b x
          rw [hGtr b x, hΦ b x]
      _ = (Fintype.card V : ℝ) - initialExpectation p Φ := hInitSub
  have hsum : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x))
      + p.expectAt 1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2) = (Fintype.card V : ℝ) := by
    rw [hEF, hEG]
    ring

  rw [hOverlap]
  unfold Trial.meanHessianTrace
  have hsub : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x))
      = (Fintype.card V : ℝ) - p.expectAt 1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2) := by
    linarith
  rw [hsub, sub_div, div_self hN]

end SpinGlass.W.GC030
