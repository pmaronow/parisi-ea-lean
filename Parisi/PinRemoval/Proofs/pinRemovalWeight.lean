module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.PinRemoval

private theorem cutWeight_nonneg {d : Dim} (S : Finset (Leaves d)) (w : Weights d)
    (a : ↥(box S)) : 0 ≤ cutWeight S w a := by
  unfold cutWeight
  split_ifs
  all_goals first
    | exact zero_le_one
    | exact le_refl 0
    | exact measureReal_nonneg

private theorem cutWeight_exists_pos {d : Dim} (S : Finset (Leaves d)) (w : Weights d) :
    ∃ a : ↥(box S), 0 < cutWeight S w a := by
  by_cases h : retained S w = 0
  · refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
    · unfold box
      exact Finset.mem_insert_self _ _
    · simp [cutWeight, h]
  · by_contra hneg
    apply h
    unfold retained
    apply Finset.sum_eq_zero
    intro a ha
    have hle : cutWeight S w ⟨a, ha⟩ ≤ 0 :=
      not_lt.mp (fun hp => hneg ⟨⟨a, ha⟩, hp⟩)
    unfold cutWeight at hle
    simp only [h, ↓reduceIte] at hle
    exact le_antisymm hle measureReal_nonneg

public theorem pinRemovalWeight : Parisi.pinRemovalWeightStatement := by
  unfold Parisi.pinRemovalWeightStatement Parisi.PinRemoval.Good
  intro d S w
  exact ⟨fun a => cutWeight_nonneg S w a, cutWeight_exists_pos S w⟩

end Parisi.PinRemoval.Proofs
