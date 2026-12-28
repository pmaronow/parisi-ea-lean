module
public import Parisi.AuxLevel.Statements.Spatial

@[expose] public section
namespace Parisi
open Spatial

theorem alHighBound_of_projection (ht : ALShiftActionStatement) (hc : ALCenterMoveStatement)
    (hb : ALDiffBoundStatement) : ALHighBoundStatement := by
  intro d L hs s v
  rw [hc d L (ht d L) hs s v]
  exact hb d L hs.2.2.2.2.2.2.2.2.1 s _

theorem alSpatial_of_sites (ht : ALShiftActionStatement) (hm : ALHighMoveStatement)
    (hb : ALHighBoundStatement) (he : ALPairEvalStatement) (hw : ALPairWeightsStatement)
    (ha : ALMixtureStatement) (hi : ALSiteMomentStatement) (hsum : ALSpaceSumStatement)
    (ho : ALSpaceOrderStatement) : ALSpatialStatement := by
  intro p d L hu hs htr
  have h := ha p d L (fun ω => he d L _) (hw d L _ (hu.2.2.2.2.2.1 _ _ ∅).1)
  have hle := ho p d L h (hb d L hs (unit d L))
  rw [hsum p d L h (hi p d L hu htr (hm d L (ht d L) hs htr)), mul_comm (alN d L)] at hle
  have hN : 0 < alN d L := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hN).mpr hle

end Parisi
