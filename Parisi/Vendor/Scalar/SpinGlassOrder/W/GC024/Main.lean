-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC024

open SpinGlass.BP.GRID0

theorem prefix_eq_segment {V : Type} (p : Trial V) (hgrid : IsTrialGrid p.law p.levels)
    (q : ℝ) (hq : 0 ≤ q) :
    p.levels.filter (fun r ↦ r < q) ++ [q] = p.segment 0 q := by
  obtain ⟨hhead, -, hpair, -⟩ := hgrid
  have hstruct : ∃ rest : List ℝ, p.levels = 0 :: rest ∧ ∀ t ∈ rest, 0 < t := by
    cases hl : p.levels with
    | nil => simp [hl] at hhead
    | cons a rest =>
      rw [hl] at hhead hpair
      have ha : a = 0 := by simpa using hhead
      subst ha
      exact ⟨rest, rfl, fun t ht ↦ (List.pairwise_cons.1 hpair).1 t ht⟩
  obtain ⟨rest, hL, hpos⟩ := hstruct
  unfold Trial.segment
  rw [hL]
  rcases hq.eq_or_lt with h0 | hqpos
  · subst h0
    simp only [ite_true]
    have hr : rest.filter (fun r ↦ decide (r < 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      have := hpos t ht
      simp only [decide_eq_true_eq, not_lt]
      exact this.le
    simp [hr]
  · simp only [(ne_of_lt hqpos), ite_false]
    have hL' : (0 :: rest).filter (fun r ↦ decide (r < q)) =
        0 :: rest.filter (fun t ↦ decide (t < q)) := by
      rw [List.filter_cons_of_pos (p := fun r ↦ decide (r < q)) (by simpa using hqpos)]
    have hR' : (0 :: rest).filter (fun t ↦ decide (0 < t ∧ t < q)) =
        rest.filter (fun t ↦ decide (t < q)) := by
      rw [List.filter_cons_of_neg (p := fun t ↦ decide (0 < t ∧ t < q)) (by simp)]
      exact List.filter_congr fun t ht ↦ by simp [hpos t ht]
    rw [hL', hR']

theorem main : SpinGlass.BP.GC.HistoryExpectation := by
  intro V _ p hp q hq f
  obtain ⟨-, -, hgrid⟩ := hp
  have hseg := prefix_eq_segment p hgrid q hq.1
  unfold Trial.expectAt Trial.transition SpinGlass.BP.GC.initialExpectation
  dsimp only
  congr 1
  funext ω
  rw [hseg]

end SpinGlass.W.GC024
