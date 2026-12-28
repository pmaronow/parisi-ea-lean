module
public import Parisi.AuxLevel.Statements.Scale

@[expose] public section
open Filter
namespace Parisi
open Spatial

theorem alScale_of_bounds (ht : ALThresholdStatement) (hc : ALCeilingStatement)
    (hr : ALRankCostStatement) (ha : ALAbsorbStatement) : ALScaleStatement := by
  filter_upwards [ht] with d hd
  intro p L hu hs
  obtain ⟨hn, hl, hu', hδ⟩ := hc d hd hu.1
  exact ⟨hn, ha _ _ _ hd hl (hr d L hu' hδ hs.2.2.2.2.2.2.2.2.2.2.2)⟩

theorem alSampling_of_one (ho : ALLeafOneStatement) : ALSamplingStatement := by
  intro p d L hp hu
  have he := (hp.1 1 ⟨zero_le_one, le_rfl⟩).1 (fun _ _ _ => 1)
    measurable_const (fun _ _ _ => le_of_eq (abs_one : |(1 : ℝ)| = 1))
  exact ⟨he.symm.trans (ho p d L hu), hp.2.2.2.2.2⟩

end Parisi
