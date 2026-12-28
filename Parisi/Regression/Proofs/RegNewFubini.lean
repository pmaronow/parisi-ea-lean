module
public import Parisi.Regression.Statements.Transfer

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem regAfter_integrable_of_fresh (p : Parisi.Parameters) (C : Parisi.Local.Radius)
    (s : Parisi.RegSite C) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Parisi.RegMark s.U → E)
    (hf : Integrable (f ∘ Parisi.regNewMap p s) (Parisi.regFresh p s)) :
    Integrable (Parisi.regAfter p s f) (Parisi.regLaw p s) := by
  unfold Parisi.regFresh at hf
  exact hf.integral_prod_left

private theorem regNewFubini_eq_of_fresh (p : Parisi.Parameters) (C : Parisi.Local.Radius)
    (s : Parisi.RegSite C) [IsProbabilityMeasure (Parisi.regLaw p s)] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Parisi.RegMark s.U → E)
    (hf : Integrable (f ∘ Parisi.regNewMap p s) (Parisi.regFresh p s)) :
    (∫ y,f (Parisi.regNewMap p s y) ∂Parisi.regFresh p s) =
      ∫ x, Parisi.regAfter p s f x ∂Parisi.regLaw p s := by
  unfold Parisi.regFresh at hf ⊢
  unfold Parisi.regAfter
  exact integral_prod (fun y => f (Parisi.regNewMap p s y)) hf

public theorem RegNewFubini : Parisi.RegNewFubiniStatement := by
  intro p C s _hprob E _ _ _ f hf
  exact ⟨regAfter_integrable_of_fresh p C s f hf, regNewFubini_eq_of_fresh p C s f hf⟩

end Parisi.Regression.Proofs
