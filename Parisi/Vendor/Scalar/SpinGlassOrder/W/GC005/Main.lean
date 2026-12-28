-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC005

open SpinGlass SpinGlass.BP.GRID0 Set
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

theorem history_nil_eq_continuation (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (f : Config V → ℝ) (S : List ℝ) :
    gridHistoryMean bonds c ν [] (fun y ↦ finiteGibbsMean (Sum.elim bonds y) f) S =
      gridContinuationMean bonds c ν f S := by
  induction S with
  | nil => funext x; rfl
  | cons q S ih =>
    cases S with
    | nil => funext x; rfl
    | cons r rest =>
      funext x
      simp only [gridHistoryMean, gridContinuationMean, List.append_nil]
      rw [ih]

theorem levels_split (p : Trial V) (hp : p.Valid) :
    ∃ L : List ℝ, p.levels = L ++ [1] ∧ ∀ t ∈ L, t < 1 := by
  obtain ⟨_, hlast, hpair, _⟩ := hp.2.2
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp hlast
  refine ⟨L, hL, ?_⟩
  rw [hL] at hpair
  intro t ht
  exact (List.pairwise_append.mp hpair).2.2 t ht 1 (by simp)

theorem tailAt_one (p : Trial V) (hp : p.Valid) : p.tailAt 1 = [] := by
  obtain ⟨L, hL, hlt⟩ := levels_split p hp
  unfold Trial.tailAt
  rw [List.filter_eq_nil_iff]
  intro a ha
  rw [hL, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · simp [not_lt.mpr (hlt a ha).le]
  · simp

theorem segment_one_eq (p : Trial V) (hp : p.Valid) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    p.segment q 1 = q :: p.tailAt q := by
  obtain ⟨L, hL, hlt⟩ := levels_split p hp
  by_cases hq1 : q = 1
  · subst hq1
    rw [tailAt_one p hp]
    simp [Trial.segment]
  · have hqlt : q < 1 := lt_of_le_of_ne hq.2 hq1
    have hkey : L.filter (fun t ↦ q < t) = L.filter (fun t ↦ q < t ∧ t < 1) := by
      apply List.filter_congr
      intro t ht
      simp [hlt t ht]
    unfold Trial.segment Trial.tailAt
    rw [hL]
    simp [hq1, List.filter_append, hkey, hqlt]

theorem main : SpinGlass.BP.GC.ContinuationThroughTerminal := by
  unfold SpinGlass.BP.GC.ContinuationThroughTerminal
  intro V _ p hp q hq b x f
  unfold Trial.continuation Trial.transition
  rw [tailAt_one p hp, segment_one_eq p hp q hq]
  exact (congrFun (history_nil_eq_continuation b p.variances.2.1 p.law f (q :: p.tailAt q)) x).symm

end

end SpinGlass.W.GC005
