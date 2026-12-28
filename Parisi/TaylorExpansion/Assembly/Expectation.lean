module
public import Parisi.TaylorExpansion.Statements.Expectation

public section
namespace Parisi
open MeasureTheory Spatial Cascade

theorem tayAmbient_of_weightMap (mass : TayLeafMassStatement) (weightsOK : TayWeightMapStatement) :
    TayAmbientStatement := by
  intro d L
  obtain ⟨hm, ht⟩ := mass _ (exponent d)
  have hw := weightsOK _ (exponent d) hm ht
  refine ⟨hw, ?_⟩
  unfold ambient treeLaw markedLaw
  infer_instance

theorem tayIntegrals_of_domination (ambientOK : TayAmbientStatement)
    (cyl : TayCylinderStatement) (dom : TayDominatedStatement) : TayIntegralsStatement := by
  intro d L G hG n U hU
  obtain ⟨hm, hb, hi⟩ := cyl d L n U hU
  exact dom d L (ambientOK d L) G U hm (hi G hG) hb

theorem tayLinear_of_leaves (mass : TayLeafMassStatement) (weightsOK : TayWeightMapStatement)
    (cyl : TayCylinderStatement) (dom : TayDominatedStatement) (lift : TayLiftStatement) :
    TayLinearStatement := by
  have ha := tayAmbient_of_weightMap mass weightsOK
  have hi := tayIntegrals_of_domination ha cyl dom
  intro p d L h
  exact lift p d L h (ha d L).2 (hi d L)

end Parisi
