-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS037

open SpinGlass.BP.GRID0 SpinGlass.BP.GS MeasureTheory Set
open scoped BigOperators Classical Matrix

theorem trace_le_card_mul {V : Type} [Fintype V] (D : Matrix V V ℝ) (R : ℝ)
    (h : ∀ i j, |D i j| ≤ R) : Matrix.trace D ≤ (Fintype.card V : ℝ) * R := by
  unfold Matrix.trace
  calc ∑ i, D i i ≤ ∑ _i : V, R := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i i)
    _ = (Fintype.card V : ℝ) * R := by simp

theorem main : SpinGlass.BP.GS.TerminalCurvature := by
  unfold SpinGlass.BP.GS.TerminalCurvature
  intro hKernel hCov hSq hTest hInit hExp V _ p hp δ _ hcδ hM
  have hN1 : 1 ≤ Fintype.card V := hp.1
  have hF : p.variances.Feasible := hp.2.1
  obtain ⟨-, hc, -⟩ := hF
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hN0 : (0 : ℝ) ≤ Fintype.card V := hNpos.le
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hcont, hbd⟩ := hTest hKernel hCov hSq V p hp 1 hI

  have hquad : ∀ b x, Matrix.trace (p.hessian b 1 x * p.hessian b 1 x) ≤
      (Fintype.card V : ℝ) * Matrix.trace (p.hessian b 1 x) := by
    intro b x
    obtain ⟨-, hS, -⟩ := hbd b x
    have h := hS.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have hquad0 : ∀ b x, 0 ≤ Matrix.trace (p.hessian b 1 x * p.hessian b 1 x) := by
    intro b x
    obtain ⟨hD, -, -⟩ := hbd b x
    have hsa := Matrix.posSemidef_self_mul_conjTranspose (p.hessian b 1 x)
    have hH : (p.hessian b 1 x)ᴴ = p.hessian b 1 x := hD.1
    rw [hH] at hsa
    exact hsa.trace_nonneg
  have htr0 : ∀ b x, 0 ≤ Matrix.trace (p.hessian b 1 x) := by
    intro b x
    obtain ⟨hD, -, -⟩ := hbd b x
    exact hD.trace_nonneg
  have htrU : ∀ b x, Matrix.trace (p.hessian b 1 x) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    intro b x
    obtain ⟨-, -, hb⟩ := hbd b x
    exact trace_le_card_mul _ _ (fun i j => hb i j)
  have hqU : ∀ b x, Matrix.trace (p.hessian b 1 x * p.hessian b 1 x) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
    fun b x => (hquad b x).trans (mul_le_mul_of_nonneg_left (htrU b x) hN0)

  have hm1 : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      Matrix.trace (p.hessian z.1 1 z.2 * p.hessian z.1 1 z.2)) :=
    ((hcont.matrix_mul hcont).matrix_trace).measurable
  have hm2 : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ Matrix.trace (p.hessian z.1 1 z.2)) :=
    (hcont.matrix_trace).measurable
  have hb1 : ∃ C : ℝ, ∀ z : (Bond V → ℝ) × (V → ℝ),
      |Matrix.trace (p.hessian z.1 1 z.2 * p.hessian z.1 1 z.2)| ≤ C :=
    ⟨(Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)), fun z =>
      abs_le.2 ⟨by linarith [hquad0 z.1 z.2, hqU z.1 z.2], hqU z.1 z.2⟩⟩
  have hb2 : ∃ C : ℝ, ∀ z : (Bond V → ℝ) × (V → ℝ),
      |Matrix.trace (p.hessian z.1 1 z.2)| ≤ C :=
    ⟨(Fintype.card V : ℝ) * (Fintype.card V : ℝ), fun z =>
      abs_le.2 ⟨by linarith [htr0 z.1 z.2, mul_nonneg hN0 hN0], htrU z.1 z.2⟩⟩
  obtain ⟨hprob, hint⟩ := hExp hKernel hInit V p hp 1 hI
  have hE1 : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x * p.hessian b 1 x)) =
      ∫ z, Matrix.trace (p.hessian z.1 1 z.2 * p.hessian z.1 1 z.2) ∂historyLaw p 1 :=
    (hint _ hm1 hb1).2
  have hE2 : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x)) =
      ∫ z, Matrix.trace (p.hessian z.1 1 z.2) ∂historyLaw p 1 :=
    (hint _ hm2 hb2).2
  have hint1 : Integrable (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      Matrix.trace (p.hessian z.1 1 z.2 * p.hessian z.1 1 z.2)) (historyLaw p 1) :=
    (hint _ hm1 hb1).1
  have hint2 : Integrable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ Matrix.trace (p.hessian z.1 1 z.2))
      (historyLaw p 1) :=
    (hint _ hm2 hb2).1

  obtain ⟨-, -, -, -, -, -, -, hH⟩ := hCov hKernel V p hp
  have hTr : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x)) =
      (1 - p.meanOverlap 1) * (Fintype.card V : ℝ) := by
    unfold Trial.meanHessianTrace at hH
    rw [div_eq_iff hNpos.ne'] at hH
    exact hH

  have hmono : ∫ z, Matrix.trace (p.hessian z.1 1 z.2 * p.hessian z.1 1 z.2) ∂historyLaw p 1 ≤
      ∫ z, (Fintype.card V : ℝ) * Matrix.trace (p.hessian z.1 1 z.2) ∂historyLaw p 1 :=
    integral_mono hint1 (hint2.const_mul _) (fun z => hquad z.1 z.2)
  rw [integral_const_mul, ← hE2, hTr] at hmono
  have hQ : p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x * p.hessian b 1 x)) ≤
      (Fintype.card V : ℝ) * ((1 - p.meanOverlap 1) * (Fintype.card V : ℝ)) := by
    rw [hE1]
    exact hmono

  unfold Trial.overlapSlope
  have hfin : p.variances.2.1 / (Fintype.card V : ℝ) *
      p.expectAt 1 (fun b x ↦ Matrix.trace (p.hessian b 1 x * p.hessian b 1 x)) ≤
      p.variances.2.1 * (Fintype.card V : ℝ) * (1 - p.meanOverlap 1) := by
    refine (mul_le_mul_of_nonneg_left hQ (div_nonneg hc hN0)).trans (le_of_eq ?_)
    field_simp
  have h1M : 1 - p.meanOverlap 1 ≤ δ / 2 := by linarith [(abs_le.1 hM).1]
  have hstep : p.variances.2.1 * (Fintype.card V : ℝ) * (1 - p.meanOverlap 1) ≤
      p.variances.2.1 * (Fintype.card V : ℝ) * (δ / 2) :=
    mul_le_mul_of_nonneg_left h1M (mul_nonneg hc hN0)
  have hhalf : p.variances.2.1 * (Fintype.card V : ℝ) * (δ / 2) ≤ 1 / 2 := by
    have : p.variances.2.1 * (Fintype.card V : ℝ) * (δ / 2) =
        (p.variances.2.1 * (Fintype.card V : ℝ) * δ) / 2 := by ring
    rw [this]
    linarith
  exact hfin.trans (hstep.trans hhalf)

end SpinGlass.W.GS037
