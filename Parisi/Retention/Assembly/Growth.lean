module
public import Parisi.Retention.Statements.Growth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Local Contracts

theorem retentionRowLimit_of_defect (h : retentionRowDefectStatement) :
    retentionRowLimitStatement := by
  intro D hd
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hs : Tendsto (fun n => Real.sqrt (defect (D n).K)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hd.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact h (D n))

theorem retentionGrowth_of_bounds (hr : retentionRowLimitStatement)
    (hb : retentionRowThinStatement) (hg : retentionSizeCriterionStatement) :
    retentionGrowthStatement := by
  intro D hd ht
  exact hg _ _ _ (hr D hd) ht (fun n => hb (D n))

theorem retentionExclusion_of_growth (hg : retentionGrowthStatement)
    (hw : retentionBadSystemsStatement) : retentionExclusionStatement := by
  intro lower p C ε hε hbad
  obtain ⟨D, hr, hd, hb, ha⟩ := hw p C ε hbad
  have reg : regular C D := ⟨hr, hg D hd hb, hd, hb⟩
  obtain ⟨n, hn⟩ := ((lower p C D reg).1 (ε / 2) (half_pos hε)).exists
  linarith only [hn, ha n, hε]

end Parisi
