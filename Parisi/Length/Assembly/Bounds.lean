module
public import Parisi.Length.Statements.Bounds
public import Parisi.Main.Interface
import Mathlib.Data.PNat.Order
import Mathlib.Tactic.Linarith

public section
open Filter
namespace Parisi
open Parisi.Main Parisi.Contracts

theorem lengthEmpty_of_first (hfirst : lengthFirstDistanceStatement) : lengthEmptyStatement := by
  intro p d P h
  rcases hfirst p d P with ⟨ht, _⟩ | ⟨z, hz, hc, _⟩
  · exact ⟨ht, by rw [ht, WithTop.map_top], by rw [logRatio, ht, WithTop.map_top]⟩
  · exact ((h z hz).not_ge hc).elim

theorem lengthThreshold_of_first_empty (hfirst : lengthFirstDistanceStatement)
    (hempty : lengthEmptyStatement) : lengthThresholdStatement := by
  intro p d P R
  rcases hfirst p d P with ⟨_, hn⟩ | ⟨z, hz, hc, heq, hmin⟩
  · rw [(hempty p d P hn).2.1]
    exact ⟨fun _ w hw => hn w hw.1, fun _ => WithTop.coe_lt_top R⟩
  · rw [heq]
    change ((R : WithTop ℝ) < ((latticeDist 0 z : ℝ) : WithTop ℝ)) ↔ _
    rw [WithTop.coe_lt_coe]
    constructor
    · intro h w hw
      apply lt_of_not_ge
      intro hwc
      exact h.not_ge ((Nat.cast_le.mpr (hmin w hw.1 hwc)).trans hw.2)
    · intro h
      exact lt_of_not_ge fun hle => (h z ⟨hz, hle⟩).not_ge hc

theorem lengthStrict : lengthStrictStatement := by
  have margin (v c : ℝ) (hv : 0 < v) (he : |c - v / 3| ≤ v / 12) : v / 6 < c := by
    linarith only [hv, (abs_le.mp he).1]
  intro p hv a d h P z hz
  exact margin _ _ hv (h P 0 z hz).2

theorem lengthScaleBound_of_strict_threshold (hs : lengthStrictStatement)
    (ht : lengthThresholdStatement) : lengthScaleBoundStatement := by
  intro p hv a d h P
  exact (ht p d P (scale d a)).mpr (hs p hv a d h P)

theorem lengthLogIff_of_first_comparison (hfirst : lengthFirstDistanceStatement)
    (hlog : lengthLogComparisonStatement) : lengthLogIffStatement := by
  intro p d hd P a
  refine hlog d hd (xi P) ?_ a
  rcases hfirst p d P with ⟨ht, _⟩ | ⟨z, hz, _, heq, _⟩
  · rw [ht]
    exact WithTop.coe_lt_top (0 : ℕ)
  · rw [heq]
    exact WithTop.coe_lt_coe.mpr hz

theorem lengthLimitIff_of_logIff (hlog : lengthLogIffStatement) : lengthLimitIffStatement := by
  intro p P
  constructor
  · intro h b
    have hb : 0 < |b| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg b) zero_lt_one
    have hle : b ≤ |b| + 1 := (le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)
    filter_upwards [eventually_gt_atTop (1 : Dim), h _ hb] with d hd hx
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) ((hlog p d hd (P d) _).mp hx)
  · intro h a _
    filter_upwards [eventually_gt_atTop (1 : Dim), h a] with d hd hx
    exact (hlog p d hd (P d) a).mpr hx

theorem length_of_scaleBound_logIff (hs : lengthScaleBoundStatement)
    (hlog : lengthLogIffStatement) : LengthStatement := by
  intro p hv a _
  filter_upwards [eventually_gt_atTop (1 : Dim)] with d hd
  intro h P
  have hx := hs p hv a d h P
  exact ⟨hx, (hlog p d hd P a).mp hx⟩

end Parisi
