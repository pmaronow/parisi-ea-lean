-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

namespace SpinGlass.W.GC001

open Set

theorem main : SpinGlass.BP.GC.GridCellInduction := by
  intro V p P hdiag hcell hcat
  classical

  have key : ∀ n : ℕ, ∀ q r : ℝ, q ∈ Icc (0 : ℝ) 1 → r ∈ Icc q 1 →
      (p.levels.toFinset.filter (fun s ↦ s ∈ Ioo q r)).card = n → P q r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro q r hq hr hn
    rcases eq_or_lt_of_le hr.1 with h | h
    ·
      rw [← h]
      exact hdiag q hq
    · by_cases hempty : p.levels.toFinset.filter (fun s ↦ s ∈ Ioo q r) = ∅
      ·
        apply hcell
        refine ⟨hq.1, h, hr.2, fun s hs hI => ?_⟩
        have hmem : s ∈ p.levels.toFinset.filter (fun s ↦ s ∈ Ioo q r) :=
          Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs, hI⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty s hmem
      ·
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hempty
        have hsI : s ∈ Ioo q r := (Finset.mem_filter.1 hs).2
        obtain ⟨hqs, hsr⟩ := mem_Ioo.1 hsI
        have hs1 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hsr hr.2)
        have hsub1 : p.levels.toFinset.filter (fun t ↦ t ∈ Ioo q s) ⊆
            p.levels.toFinset.filter (fun t ↦ t ∈ Ioo q r) := by
          intro x hx
          rw [Finset.mem_filter, mem_Ioo] at hx ⊢
          exact ⟨hx.1, hx.2.1, lt_trans hx.2.2 hsr⟩
        have hsub2 : p.levels.toFinset.filter (fun t ↦ t ∈ Ioo s r) ⊆
            p.levels.toFinset.filter (fun t ↦ t ∈ Ioo q r) := by
          intro x hx
          rw [Finset.mem_filter, mem_Ioo] at hx ⊢
          exact ⟨hx.1, lt_trans hqs hx.2.1, hx.2.2⟩
        have hnot1 : s ∉ p.levels.toFinset.filter (fun t ↦ t ∈ Ioo q s) := fun h' =>
          lt_irrefl s (mem_Ioo.1 (Finset.mem_filter.1 h').2).2
        have hnot2 : s ∉ p.levels.toFinset.filter (fun t ↦ t ∈ Ioo s r) := fun h' =>
          lt_irrefl s (mem_Ioo.1 (Finset.mem_filter.1 h').2).1
        have hlt1 : (p.levels.toFinset.filter (fun t ↦ t ∈ Ioo q s)).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub1 |>.2 ⟨s, hs, hnot1⟩)
        have hlt2 : (p.levels.toFinset.filter (fun t ↦ t ∈ Ioo s r)).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub2 |>.2 ⟨s, hs, hnot2⟩)
        have hPqs : P q s :=
          ih _ hlt1 q s hq ⟨le_of_lt hqs, hs1⟩ rfl
        have hPsr : P s r :=
          ih _ hlt2 s r ⟨le_of_lt (lt_of_le_of_lt hq.1 hqs), hs1⟩ ⟨le_of_lt hsr, hr.2⟩ rfl
        exact hcat q s r hq ⟨le_of_lt hqs, hs1⟩ ⟨le_of_lt hsr, hr.2⟩ hPqs hPsr
  intro q hq r hr
  exact key _ q r hq hr rfl

end SpinGlass.W.GC001
