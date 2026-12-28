-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS003

open MeasureTheory Set SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped Classical

noncomputable section

theorem grid_cons {levels : List ℝ} (h0 : levels.head? = some 0)
    (hs : levels.Pairwise (· < ·)) :
    ∃ rest : List ℝ, levels = 0 :: rest ∧ ∀ t ∈ rest, 0 < t := by
  match levels, h0, hs with
  | a :: rest, h0, hs =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    exact ⟨rest, rfl, fun t ht ↦ (List.pairwise_cons.mp hs).1 t ht⟩

theorem filter_below_eq {levels : List ℝ} (h0 : levels.head? = some 0)
    (hs : levels.Pairwise (· < ·)) {q : ℝ} (hq : 0 < q) :
    levels.filter (fun r ↦ r < q) = 0 :: levels.filter (fun t ↦ 0 < t ∧ t < q) := by
  obtain ⟨rest, rfl, hrest⟩ := grid_cons h0 hs
  have hrestEq : rest.filter (fun r ↦ r < q) = rest.filter (fun t ↦ 0 < t ∧ t < q) := by
    apply List.filter_congr
    intro t ht
    rw [decide_eq_decide]
    exact ⟨fun h ↦ ⟨hrest t ht, h⟩, fun h ↦ h.2⟩
  simp [hq, hrestEq]

theorem filter_zero_nil {levels : List ℝ} (h0 : levels.head? = some 0)
    (hs : levels.Pairwise (· < ·)) :
    levels.filter (fun r ↦ r < 0) = [] := by
  obtain ⟨rest, rfl, hrest⟩ := grid_cons h0 hs
  rw [List.filter_eq_nil_iff]
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · simp
  · simp only [decide_eq_true_eq, not_lt]
    exact (hrest a ha).le

theorem main : SpinGlass.BP.GS.InitialHistoryFormula := by
  intro V _ p hp q hq f
  have hgrid : IsTrialGrid p.law p.levels := hp.2.2
  have h0 : p.levels.head? = some 0 := hgrid.1
  have hs : p.levels.Pairwise (· < ·) := hgrid.2.2.1
  unfold Trial.expectAt Trial.transition
  by_cases hq0 : q = 0
  · subst hq0
    have hL : p.levels.filter (fun r ↦ r < 0) ++ [(0:ℝ)] = p.segment 0 0 := by
      rw [filter_zero_nil h0 hs]
      simp [Trial.segment]
    rw [hL]
  · have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
    have hL : p.levels.filter (fun r ↦ r < q) ++ [q] = p.segment 0 q := by
      rw [filter_below_eq h0 hs hqpos]
      simp [Trial.segment, Ne.symm hq0]
    rw [hL]

end

end SpinGlass.W.GS003
