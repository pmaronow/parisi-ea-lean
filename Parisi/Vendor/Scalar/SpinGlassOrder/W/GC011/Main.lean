-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC011

open SpinGlass.BP.GC SpinGlass.BP.GRID0 MeasureTheory Set
open scoped BigOperators Classical ContDiff

noncomputable section

lemma abs_apply_le_of_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) {m : Fin n → E}
    (hm : ∀ j, ‖m j‖ ≤ 1) {B : ℝ} (hM : ‖M‖ ≤ B) : |M m| ≤ B := by
  have h1 : ‖M m‖ ≤ ‖M‖ * ∏ j, ‖m j‖ := M.le_opNorm m
  have h2 : ∏ j, ‖m j‖ ≤ 1 := Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hm j)
  have h0 : 0 ≤ ‖M‖ := norm_nonneg M
  have h3 : ‖M‖ * ∏ j, ‖m j‖ ≤ B :=
    calc ‖M‖ * ∏ j, ‖m j‖ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left h2 h0
      _ = ‖M‖ := mul_one _
      _ ≤ B := hM
  rw [← Real.norm_eq_abs]
  exact h1.trans h3

lemma norm_spatial_unit_le {V : Type} [Fintype V] (i : V) :
    ‖((0 : ℝ), (Pi.single i (1 : ℝ) : V → ℝ))‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp
  · show ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ ≤ 1
    rw [Pi.norm_single]
    simp

def timeVec {V : Type} [Fintype V] (is : List V) : Fin (is.length + 1) → ℝ × (V → ℝ) :=
  Fin.cons ((1 : ℝ), (0 : V → ℝ))
    (fun j : Fin is.length => ((0 : ℝ), (Pi.single (is.get j) (1 : ℝ) : V → ℝ)))

lemma norm_timeVec_le {V : Type} [Fintype V] (is : List V) (j : Fin (is.length + 1)) :
    ‖timeVec is j‖ ≤ 1 := by
  induction j using Fin.cases with
  | zero =>
    simp only [timeVec, Fin.cons_zero]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp
    · simp
  | succ j =>
    simp only [timeVec, Fin.cons_succ]
    exact norm_spatial_unit_le _

theorem isTransitionTest_spatial {V : Type} [Fintype V]
    (hS : StripSpatialJets) (hT : StripTimeJets)
    (U : ℝ → (V → ℝ) → ℝ) (l u : ℝ) (hl : l < u)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc l u ×ˢ univ))
    (B : ℕ → ℝ)
    (hB : ∀ n : ℕ, 0 < n → ∀ z ∈ Icc l u ×ˢ univ,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry U) (Icc l u ×ˢ univ) z‖ ≤ B n)
    (is : List V) (hne : is ≠ []) :
    IsTransitionTest l u (fun r ↦ spatialPartial is (U r))
      (timePartial l u (fun r ↦ spatialPartial is (U r))) := by
  have hpos : 0 < is.length := List.length_pos_iff.mpr hne

  have hspat : ∀ L : List V, ∀ r ∈ Icc l u, ∀ x,
      spatialPartial L (U r) x =
        iteratedFDerivWithin ℝ L.length (Function.uncurry U) (Icc l u ×ˢ univ) (r, x)
          (fun j : Fin L.length => ((0 : ℝ), (Pi.single (L.get j) (1 : ℝ) : V → ℝ))) :=
    fun L r hr x => (hS V l u U hl hU L).2 r hr x

  have hsp : ∀ L : List V, 0 < L.length → ∀ r ∈ Icc l u, ∀ x,
      |spatialPartial L (U r) x| ≤ B L.length := by
    intro L hL r hr x
    rw [hspat L r hr x]
    exact abs_apply_le_of_norm_le _ (fun j => norm_spatial_unit_le (L.get j))
      (hB L.length hL (r, x) ⟨hr, mem_univ _⟩)

  have hdt : ∀ r ∈ Icc l u, ∀ x,
      timePartial l u (fun s ↦ spatialPartial is (U s)) r x =
        iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) (Icc l u ×ˢ univ) (r, x)
          (timeVec is) := by
    intro r hr x
    have hH := hT hS V l u U hl hU is r hr x
    unfold timePartial
    exact hH.derivWithin (uniqueDiffOn_Icc hl r hr)
  have htime : ∀ r ∈ Icc l u, ∀ x,
      |timePartial l u (fun s ↦ spatialPartial is (U s)) r x| ≤ B (is.length + 1) := by
    intro r hr x
    rw [hdt r hr x]
    exact abs_apply_le_of_norm_le _ (fun j => norm_timeVec_le is j)
      (hB (is.length + 1) (Nat.succ_pos _) (r, x) ⟨hr, mem_univ _⟩)

  have hsmooth : ∀ r ∈ Icc l u, ContDiff ℝ 2 (spatialPartial is (U r)) := by
    intro r hr
    have hF := (hS V l u U hl hU is).1
    have hc : ContDiffOn ℝ ∞ (fun x : V → ℝ ↦ Function.uncurry
        (fun s ↦ spatialPartial is (U s)) (r, x)) univ :=
      hF.comp ((contDiff_const (c := r)).prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨hr, mem_univ _⟩)
    have hc2 : ContDiff ℝ ∞ (spatialPartial is (U r)) := contDiffOn_univ.1 hc
    exact hc2.of_le (by simp)

  have hcont : ∀ L : List V, ContinuousOn
      (fun z : ℝ × (V → ℝ) ↦ spatialPartial L (U z.1) z.2) (Icc l u ×ˢ univ) :=
    fun L => (hS V l u U hl hU L).1.continuousOn
  have huniq : UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (V → ℝ))) :=
    (uniqueDiffOn_Icc hl).prod uniqueDiffOn_univ
  have hIter : ContinuousOn
      (iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) (Icc l u ×ˢ univ))
      (Icc l u ×ˢ univ) :=
    hU.continuousOn_iteratedFDerivWithin (by simp) huniq
  have hTc : ContinuousOn
      (fun z : ℝ × (V → ℝ) ↦
        iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) (Icc l u ×ˢ univ) z
          (timeVec is)) (Icc l u ×ˢ univ) :=
    (continuous_eval_const _).comp_continuousOn hIter
  have hdtc : ContinuousOn
      (fun z : ℝ × (V → ℝ) ↦ timePartial l u (fun s ↦ spatialPartial is (U s)) z.1 z.2)
      (Icc l u ×ˢ univ) :=
    hTc.congr (fun z hz => hdt z.1 hz.1 z.2)
  have hG : ContinuousOn
      (fun z : ℝ × (V → ℝ) ↦ coordinatePartial (fun y ↦ spatialPartial is (U z.1) y) z.2)
      (Icc l u ×ˢ univ) :=
    continuousOn_pi.2 fun i => hcont (i :: is)
  have hH : ContinuousOn
      (fun z : ℝ × (V → ℝ) ↦ fieldHessian (fun y ↦ spatialPartial is (U z.1) y) z.2)
      (Icc l u ×ˢ univ) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hcont (j :: i :: is)
  refine ⟨fun r hr => ⟨hsmooth r hr, fun x => ?_⟩, ?_, ?_⟩
  · have hH' := hT hS V l u U hl hU is r hr x
    show HasDerivWithinAt (fun s ↦ spatialPartial is (U s) x)
      (timePartial l u (fun s ↦ spatialPartial is (U s)) r x) (Icc l u) r
    rw [hdt r hr x]
    exact hH'
  · exact (hcont is).prodMk (hdtc.prodMk (hG.prodMk hH))
  · refine ⟨|B is.length| + |B (is.length + 1)| + |B (is.length + 1 + 1)|, ?_⟩
    intro r hr x
    have h0 := abs_nonneg (B is.length)
    have h1 := abs_nonneg (B (is.length + 1))
    have h2 := abs_nonneg (B (is.length + 1 + 1))
    have e0 := le_abs_self (B is.length)
    have e1 := le_abs_self (B (is.length + 1))
    have e2 := le_abs_self (B (is.length + 1 + 1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · show |spatialPartial is (U r) x| ≤ _
      have := hsp is hpos r hr x
      linarith
    · show |timePartial l u (fun s ↦ spatialPartial is (U s)) r x| ≤ _
      have := htime r hr x
      linarith
    · intro i
      show |spatialPartial (i :: is) (U r) x| ≤ _
      have := hsp (i :: is) (by simp) r hr x
      simp only [List.length_cons] at this
      linarith
    · intro i j
      show |spatialPartial (j :: i :: is) (U r) x| ≤ _
      have := hsp (j :: i :: is) (by simp) r hr x
      simp only [List.length_cons] at this
      linarith

theorem main : SpinGlass.BP.GC.CellSpatialTests := by
  intro hS hT V _ p hcell l u hcu b is hne
  have hl : l < u := hcu.2.1
  have hU : ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) :=
    (hcell l u hcu).smooth b
  have hB : ∀ n : ℕ, ∃ B : ℝ, 0 < n → ∀ z ∈ Icc l u ×ˢ univ,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) z‖ ≤ B := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨B, hB⟩ := (hcell l u hcu).bounded n hn
      exact ⟨B, fun _ => hB b⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose B hB using hB
  exact isTransitionTest_spatial hS hT (p.potential b) l u hl hU B hB is hne

end

end SpinGlass.W.GC011
