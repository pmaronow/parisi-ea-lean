-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS002

open MeasureTheory Set
open SpinGlass.BP.GRID0

theorem cellwise_integral {V : Type} (p : Trial V) (F g : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hb : b ≤ 1)
    (H : ∀ l u : ℝ, p.IsCell l u → a ≤ l → u ≤ b →
      ContinuousOn F (Icc l u) ∧ IntervalIntegrable g volume l u ∧
        ∀ r ∈ Ioo l u, HasDerivAt F (g r) r) :
    ∀ n : ℕ, ∀ c d : ℝ, (p.levels.toFinset.filter (fun r ↦ c < r ∧ r < d)).card = n →
      a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable g volume c d ∧ ∫ r in c..d, g r = F d - F c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c d hn hac hcd hdb
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · refine ⟨?_, by simp⟩
    simp [IntervalIntegrable]
  · by_cases hm : ∃ m ∈ p.levels, c < m ∧ m < d
    · obtain ⟨m, hmL, hcm, hmd⟩ := hm
      have hsub1 : (p.levels.toFinset.filter (fun r ↦ c < r ∧ r < m)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨m, ?_, ?_⟩
          · simp only [Finset.mem_filter, List.mem_toFinset]
            exact ⟨hmL, hcm, hmd⟩
          · intro h
            simp only [Finset.mem_filter] at h
            exact lt_irrefl m h.2.2
        · intro x hx
          simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
          exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      have hsub2 : (p.levels.toFinset.filter (fun r ↦ m < r ∧ r < d)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨m, ?_, ?_⟩
          · simp only [Finset.mem_filter, List.mem_toFinset]
            exact ⟨hmL, hcm, hmd⟩
          · intro h
            simp only [Finset.mem_filter] at h
            exact lt_irrefl m h.2.1
        · intro x hx
          simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
          exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
      obtain ⟨i1, e1⟩ := ih _ hsub1 c m rfl hac hcm.le (hmd.le.trans hdb)
      obtain ⟨i2, e2⟩ := ih _ hsub2 m d rfl (hac.trans hcm.le) hmd.le hdb
      refine ⟨i1.trans i2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2]
      ring
    · have hm' : ∀ r ∈ p.levels, c < r → d ≤ r :=
        fun r hr hcr => not_lt.mp (fun hrd => hm ⟨r, hr, hcr, hrd⟩)
      have hcell : p.IsCell c d :=
        ⟨by linarith, hlt, by linarith, fun r hr hI => absurd (hm' r hr hI.1) (not_le.mpr hI.2)⟩
      obtain ⟨hcont, hint, hder⟩ := H c d hcell hac hdb
      exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont hder hint⟩

theorem main : SpinGlass.BP.GS.GridCellIntegration := by
  intro V _ p _ a ha b hb F g H
  exact cellwise_integral p F g a b ha.1 hb.2 H _ a b rfl le_rfl hb.1 le_rfl

end SpinGlass.W.GS002

end
