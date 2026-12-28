module
public import Parisi.ParisiMinimum.Statements.Grid

public section
namespace Parisi.ParisiMinimum

theorem trialAgreement_of_lift_match (hl : TrialLiftStatement) (hm : GridMatchStatement) :
    TrialAgreementStatement := by
  intro p ν L ht
  obtain ⟨g, rfl, hs, hc⟩ := hl ν L ht
  exact ⟨g, hs, hc, hm p ν g ht⟩

theorem gridExtension_of_trialAgreement (ha : TrialAgreementStatement) :
    GridExtensionStatement := by
  intro hrec p
  have he := (hrec.1 p).1
  refine ⟨he.1, ?_⟩
  intro ν L ht x
  obtain ⟨g, hs, hc, hg⟩ := ha p ν L ht
  exact congrFun ((he.2 ν g hs hc).trans hg) x

theorem gridExtension_of_leaves (hl : TrialLiftStatement) (hm : GridMatchStatement) :
    GridExtensionStatement :=
  gridExtension_of_trialAgreement (trialAgreement_of_lift_match hl hm)

end Parisi.ParisiMinimum
