-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK031

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GRID0
open scoped Classical

lemma gridHeat_zero {V : Type} [Fintype V] (f : (V → ℝ) → ℝ) (x : V → ℝ) :
    SpinGlass.gridHeat 0 f x = f x := by
  have : IsProbabilityMeasure (standardGaussianVector V) := by
    unfold standardGaussianVector standardNormal
    infer_instance
  unfold SpinGlass.gridHeat
  simp

lemma heatTilt_zero_width {V : Type} [Fintype V] (a : ℝ) (F : (V → ℝ) → ℝ) (x : V → ℝ) :
    SpinGlass.BP.GK.heatTilt a 0 F x = F x := by
  unfold SpinGlass.BP.GK.heatTilt
  split_ifs with ha
  · rw [gridHeat_zero, Real.log_exp]
    exact inv_mul_cancel_left₀ ha.ne' _
  · exact gridHeat_zero _ _

lemma filter_gt_eq_cons (L : List ℝ) (hL : L.Pairwise (· < ·)) {r u : ℝ} (hru : r < u)
    (hu : u ∈ L) (hgap : ∀ t ∈ L, t ∉ Ioo r u) :
    L.filter (fun t ↦ r < t) = u :: L.filter (fun t ↦ u < t) := by
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hal, hL⟩ := hL
    rcases eq_or_ne a u with rfl | hne
    · have h1 : L.filter (fun t ↦ r < t) = L :=
        List.filter_eq_self.2 fun t ht ↦ by simpa using lt_trans hru (hal t ht)
      have h2 : L.filter (fun t ↦ a < t) = L :=
        List.filter_eq_self.2 fun t ht ↦ by simpa using hal t ht
      simp [hru, h1, h2]
    · have huL : u ∈ L := by
        rcases List.mem_cons.1 hu with h | h
        · exact absurd h.symm hne
        · exact h
      have hau : a < u := hal u huL
      have har : a ≤ r := by
        by_contra hc
        exact hgap a List.mem_cons_self ⟨lt_of_not_ge hc, hau⟩
      have ih' := ih hL huL (fun t ht ↦ hgap t (List.mem_cons_of_mem _ ht))
      simp [not_lt.2 har, not_lt.2 hau.le, ih']

lemma potential_on_cell {V : Type} [Fintype V] (q : Trial V) (l u : ℝ)
    (hpair : q.levels.Pairwise (· < ·))
    (hu : u ∈ q.levels) (hfree : ∀ t ∈ q.levels, t ∉ Ioo l u)
    (hcdf : ∀ m, l ≤ m → m < u → cumulative q.law m = cumulative q.law l) :
    ∀ r ∈ Icc l u, ∀ (b : Bond V → ℝ) (x : V → ℝ),
      q.potential b r x = SpinGlass.BP.GK.heatTilt (cumulative q.law l)
        (q.variances.2.1 * (u - r)) (q.potential b u) x := by
  intro r hr b x
  rcases eq_or_lt_of_le hr.2 with h | hru
  · rw [h, sub_self, mul_zero, heatTilt_zero_width]
  · have hsplit : q.tailAt r = u :: q.tailAt u := by
      unfold Trial.tailAt
      exact filter_gt_eq_cons q.levels hpair hru hu
        (fun t ht hI ↦ hfree t ht ⟨lt_of_le_of_lt hr.1 hI.1, hI.2⟩)
    have hc : cumulative q.law r = cumulative q.law l := hcdf r hr.1 (lt_of_lt_of_le hru le_rfl)
    have e1 : q.potential b r x =
        finiteGridValue b q.variances.2.1 q.law (r :: u :: q.tailAt u) x := by
      unfold Trial.potential
      rw [hsplit]
    have e3 : finiteGridValue b q.variances.2.1 q.law (r :: u :: q.tailAt u) x =
        SpinGlass.BP.GK.heatTilt (cumulative q.law r) (q.variances.2.1 * (u - r))
          (finiteGridValue b q.variances.2.1 q.law (u :: q.tailAt u)) x := rfl
    rw [e1, e3, hc]
    rfl

theorem main : SpinGlass.BP.GK.CellPotentialFormula := by
  intro hCDF hRef V _ p hp hstab l u hcell
  unfold SpinGlass.BP.GK.PotentialOnCell
  obtain ⟨hl, hlu, hu1, hfree⟩ := hcell
  have hu0 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hu1⟩
  have hR : (p.refine [u]).Valid := hRef V p hp [u] (fun q hq ↦ by
    rw [List.mem_singleton.1 hq]; exact hu0)
  obtain ⟨-, -, hgrid⟩ := hR
  have hsub : ∀ t ∈ p.levels, t ∈ (p.refine [u]).levels := by
    intro t ht
    simp [Trial.refine, ht]
  have hpot : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (y : V → ℝ),
      (p.refine [u]).potential b s y = p.potential b s y :=
    fun s hs b y ↦ hstab (p.refine [u]).levels hgrid hsub s hs b y
  have hfree' : ∀ t ∈ (p.refine [u]).levels, t ∉ Ioo l u := by
    intro t ht hI
    have ht' : t = u ∨ t ∈ p.levels := by simpa [Trial.refine] using ht
    rcases ht' with rfl | h
    · exact lt_irrefl _ hI.2
    · exact hfree t h hI
  have hcdf : ∀ m, l ≤ m → m < u →
      cumulative (p.refine [u]).law m = cumulative (p.refine [u]).law l := fun m hlm hmu ↦
    hCDF p.law (p.refine [u]).levels hgrid l m hlm
      (fun t ht hIoc ↦ hfree' t ht ⟨hIoc.1, lt_of_le_of_lt hIoc.2 hmu⟩)
  have hcore := potential_on_cell (p.refine [u]) l u hgrid.2.2.1
    (by simp [Trial.refine]) hfree' hcdf
  have hpotU : ∀ b : Bond V → ℝ, p.potential b u = (p.refine [u]).potential b u :=
    fun b ↦ funext fun y ↦ (hpot u hu0 b y).symm
  intro r hr b x
  rw [hpotU b, ← hpot r ⟨le_trans hl hr.1, le_trans hr.2 hu1⟩ b x]
  exact hcore r hr b x

end SpinGlass.W.GK031
