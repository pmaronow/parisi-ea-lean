module
public import Parisi.SingleTransfer.Statements.Symmetry

public section
namespace Parisi
open Spatial Parisi.ST Local

theorem StPathSym_of_backward (law : StSignedLawStatement) (joint : StJointSignedStatement)
    (back : StBackwardStatement) (logId : StPathLogStatement) : StPathSymStatement := by
  intro p d L R U q hc s
  exact ⟨law (joint hc.1 hc.2.1), hc.2.2.1, logId p hc (back p hc (law hc.2.1)) s⟩

theorem StStable_of_pathSym (idx : StShiftIndexStatement) (ga : StGaugeActionStatement)
    (tr : StTranslateActionStatement) (symm : StPathSymStatement) (mv : StMoveMeanStatement) :
    StStableStatement := by
  intro geo p d L hp s hs f hm hb
  constructor
  · intro τ
    exact mv p hp s hs (symm p (ga p τ) s) f hm hb
  · intro a
    exact mv p hp s hs (symm p (tr geo p a (idx a).1 (idx a).2.2) s) f hm hb

end Parisi
