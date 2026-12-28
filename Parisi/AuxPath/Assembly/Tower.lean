module
public import Parisi.AuxPath.Statements.Tower

public section
namespace Parisi
open Spatial AuxPath

theorem auxPathTower_of_leaves (scale : auxPathWalkScaleStatement)
    (lin : auxPathLinearStatement) (hnext : auxPathNextStatement)
    (cond : auxPathPrefixStatement) (ctrl : auxPathPrefixRegularStatement)
    (proj : auxPathProjectMeanStatement) (energy : auxPathEnergyStepStatement)
    (sum : auxPathEnergySumStatement) (rate : auxPathExpectedRateStatement)
    (recEq : auxPathRateRecStatement) (ends : auxPathEndpointsStatement)
    (tel : auxPathTelescopeStatement) (pos : auxPathPositionStatement)
    (wm : auxPathWeightMeasStatement) (wi : auxPathWeightIntStatement)
    (flat : auxPathFlatStatement) : auxPathTowerStatement := by
  intro d L ha hs H B hb
  have hl := lin flat wi wm d L ha H
  have hc := ctrl d L hs.1 H B hb
  have hp := proj pos scale flat cond d L ha hs H B hc
  refine ⟨sum d L H B hl hc (energy d L H B hl hc hp), ?_⟩
  intro hsq
  obtain ⟨h0, hn⟩ := ends d L hs H B hsq hl hc
  have hr := rate pos scale flat hnext d L ha hs H B hb
  have ht := tel (depth d) (prefixSquare H B) (responseAt H B) hn
    (fun k hk => by simpa only [levels, Nat.cast_add, Nat.cast_one] using recEq d L H B hl hc k hk (hr k hk))
  have hm : (∑ k ∈ Finset.range (levels d), insertion H B k) =
      ∑ k ∈ Finset.range (levels d), prefixSquare H B k :=
    Finset.sum_congr rfl fun k hk => hp.1 k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  unfold pairIdentity
  rw [hm, ← h0]
  simpa only [levels, Nat.cast_add, Nat.cast_one] using ht

end Parisi
