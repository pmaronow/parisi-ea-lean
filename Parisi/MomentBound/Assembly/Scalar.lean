module
public import Parisi.MomentBound.Statements.Scalar

@[expose] public section
namespace Parisi
open Spatial Filter

theorem mbThreshold_of_children (logs : MbLogsStatement) (orders : MbOrdersStatement)
    (decay : MbDecayStatement) (absorb : MbAbsorbStatement) : MbThresholdStatement := by
  intro K hk
  refine (logs K).mono ?_
  intro d h m hm
  obtain ⟨h4, h2, hroot, hlen⟩ := orders _ m h.1.1 hm.2
  obtain ⟨hg, he⟩ := decay d m h.1.1 hlen
  exact ⟨absorb K d m hk h.1 h4, hg, h2, h.1.2.2.2, hroot, he⟩

theorem mbClose_of_children (young : MbYoungStatement) (powers : MbPowersStatement)
    (main : MbMainTermStatement) (squares : MbSquaresStatement)
    (cost : MbCostStatement) (rearrange : MbRearrangeStatement) : MbCloseStatement := by
  intro K d m M hk hm hM small step
  obtain ⟨ht, htail, ht0, ht1, heta⟩ := powers d m hm
  obtain ⟨h1, h4, ha, hc⟩ := cost K m hk hm
  have hA : 0 ≤ mbA K m := zero_le_one.trans (h1.trans h4)
  have hy := young m M (8 * mbA K m * (1 / (d.val:ℝ))) hm hM (by positivity)
  have hx := main d m M (mbA K m) hA ht htail hy
  obtain ⟨hs, hb⟩ := squares m M (mbFloor d m) hM ht0.le ht1
  have h := rearrange M ((1/(d.val:ℝ)) * mbLoss d m M) (mbFloor d m) (mbA K m)
    (mbH K m) (4^m) (eta d) hM ht0.le heta h1 h4 ha small
    (le_trans step (add_le_add le_rfl hb)) hx hs
  exact h.trans (mul_le_mul_of_nonneg_right hc ht0.le)

end Parisi
