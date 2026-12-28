-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC015

open MeasureTheory Set
open SpinGlass.BP.GRID0 SpinGlass.BP.GC
open scoped ContDiff Classical

theorem norm_unit_pair {V : Type} [Fintype V] (a : V) :
    ‖((0 : ℝ), (Pi.single a (1 : ℝ) : V → ℝ))‖ ≤ 1 := by
  rw [Prod.norm_def, Pi.norm_single]
  simp

theorem hessian_isHermitian_on_cell {V : Type} [Fintype V] (p : Trial V) (l u : ℝ)
    (hlu : l < u) (hSpatial : StripSpatialJets) (hTime : StripTimeJets)
    (hCommute : StripPartialCommutation)
    (hsmooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ))
    (r : ℝ) (hr : r ∈ Icc l u) (b : Bond V → ℝ) (x : V → ℝ) :
    (p.hessian b r x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have h := (hCommute hSpatial hTime V l u (p.potential b) hlu (hsmooth b) r hr x i j).1
  change star (fieldHessian (p.potential b r) x j i) = fieldHessian (p.potential b r) x i j
  rw [star_trivial, h]

theorem hessian_entry_bound_on_cell {V : Type} [Fintype V] (p : Trial V) (l u : ℝ)
    (hlu : l < u) (hSpatial : StripSpatialJets)
    (hsmooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ))
    (hbound : ∃ B : ℝ, ∀ b (z : ℝ × (V → ℝ)), z ∈ Icc l u ×ˢ univ →
      ‖iteratedFDerivWithin ℝ 2 (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) z‖ ≤ B) :
    ∃ B : ℝ, ∀ r ∈ Icc l u, ∀ b x i j, |p.hessian b r x i j| ≤ B := by
  obtain ⟨B, hB⟩ := hbound
  refine ⟨B, fun r hr b x i j ↦ ?_⟩
  have hid := (hSpatial V l u (p.potential b) hlu (hsmooth b) [j, i]).2 r hr x
  have hid' : spatialPartial [j, i] (p.potential b r) x =
      iteratedFDerivWithin ℝ 2 (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) (r, x)
        (fun k ↦ ((0 : ℝ), Pi.single ([j, i].get k) (1 : ℝ))) := hid
  have hent : p.hessian b r x i j = spatialPartial [j, i] (p.potential b r) x := rfl
  rw [hent, hid']
  refine le_trans ?_ (hB b (r, x) ⟨hr, mem_univ x⟩)
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDerivWithin ℝ 2 (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ)
    (r, x)).le_opNorm _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Fin.prod_univ_two]
  exact (mul_le_mul (norm_unit_pair j) (norm_unit_pair i) (norm_nonneg _) zero_le_one).trans
    (by norm_num)

abbrev HessianGlueBound {V : Type} [Fintype V] (p : Trial V) (l u : ℝ) : Prop :=
  ∃ B : ℝ, ∀ r ∈ Icc l u, ∀ b x,
    (p.hessian b r x).IsHermitian ∧ ∀ i j, |p.hessian b r x i j| ≤ B

theorem hessianGlueBound_trans {V : Type} [Fintype V] (p : Trial V) {l s u : ℝ}
    (h1 : HessianGlueBound p l s) (h2 : HessianGlueBound p s u) :
    HessianGlueBound p l u := by
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun r hr b x ↦ ?_⟩
  rcases le_total r s with hrs | hsr
  · obtain ⟨hH, hE⟩ := hB1 r ⟨hr.1, hrs⟩ b x
    exact ⟨hH, fun i j ↦ (hE i j).trans (le_max_left _ _)⟩
  · obtain ⟨hH, hE⟩ := hB2 r ⟨hsr, hr.2⟩ b x
    exact ⟨hH, fun i j ↦ (hE i j).trans (le_max_right _ _)⟩

theorem main : SpinGlass.BP.GC.HessianGeometry := by
  intro hGrid hSpatial hTime hCommute V _ p hCells
  have key := hGrid V p (fun l u ↦ l < u → HessianGlueBound p l u)
    (fun _ _ h ↦ absurd h (lt_irrefl _))
    (by
      intro l u hc hlu
      have hF := hCells l u hc
      obtain ⟨B, hB⟩ := hessian_entry_bound_on_cell p l u hlu hSpatial hF.smooth
        (hF.bounded 2 (by norm_num))
      exact ⟨B, fun r hr b x ↦ ⟨hessian_isHermitian_on_cell p l u hlu hSpatial hTime hCommute
        hF.smooth r hr b x, fun i j ↦ hB r hr b x i j⟩⟩)
    (by
      intro l s u _ hs hu hLS hSU hlu
      have hls : l ≤ s := hs.1
      have hsu : s ≤ u := hu.1
      rcases hls.lt_or_eq with h1 | h1 <;> rcases hsu.lt_or_eq with h2 | h2
      · exact hessianGlueBound_trans p (hLS h1) (hSU h2)
      · subst h2
        exact hLS h1
      · subst h1
        exact hSU h2
      · exfalso
        linarith)
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  exact key zero_lt_one

end SpinGlass.W.GC015
