-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS023

open MeasureTheory Set

theorem main : SpinGlass.BP.GS.NeighborIntegralSigns := by
  intro V _ p q δ hM hup hdown hmin
  unfold SpinGlass.BP.GS.NeighborSigns

  have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun r ↦ p.meanOverlap r - r) volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.sub
    · exact hM.mono (uIcc_subset_Icc ha hb)
    · exact continuousOn_id
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) 1 := q.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun hlt1 ↦ ?_, fun hpos ↦ ?_⟩
  ·
    obtain ⟨hlev, hcell⟩ := hup hlt1
    obtain ⟨h0, hlt, hle1, -⟩ := hcell
    have hqδ : (q : ℝ) + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], hle1⟩
    have hmin' := hmin ⟨(q : ℝ) + δ, hqδ⟩ hlev
    unfold SpinGlass.BP.GRID0.Trial.massVariationLowerTail at hmin'
    have hsplit : (∫ r in (q : ℝ)..1, (p.meanOverlap r - r)) =
        (∫ r in (q : ℝ)..((q : ℝ) + δ), (p.meanOverlap r - r)) +
          ∫ r in ((q : ℝ) + δ)..1, (p.meanOverlap r - r) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _ hq hqδ)
        (hint _ _ hqδ h1)).symm
    exact ⟨hle1, by simp only at hmin'; linarith⟩
  ·
    obtain ⟨hlev, hcell⟩ := hdown hpos
    obtain ⟨h0, hlt, hle1, -⟩ := hcell
    have hqδ : (q : ℝ) - δ ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith [hq.2]⟩
    have hmin' := hmin ⟨(q : ℝ) - δ, hqδ⟩ hlev
    unfold SpinGlass.BP.GRID0.Trial.massVariationLowerTail at hmin'
    have hsplit : (∫ r in ((q : ℝ) - δ)..1, (p.meanOverlap r - r)) =
        (∫ r in ((q : ℝ) - δ)..(q : ℝ), (p.meanOverlap r - r)) +
          ∫ r in (q : ℝ)..1, (p.meanOverlap r - r) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _ hqδ hq)
        (hint _ _ hq h1)).symm
    exact ⟨h0, by simp only at hmin'; linarith⟩

end SpinGlass.W.GS023
