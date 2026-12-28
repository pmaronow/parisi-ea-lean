module
public import Parisi.Regression.Statements.Branch

public section
open MeasureTheory
namespace Parisi

theorem RegEvaluated_of_lift (lift : RegLiftStatement) (cond : RegConditionalStatement)
    (meas : RegMarkMeasurableStatement) (alg : RegMarkAlgebraStatement)
    (data : RegMarkInputStatement) (word : RegResidualWordStatement) : RegEvaluatedStatement := by
  intro gauss rep shift p C s n F ω he hm l
  have b := data p C s n F ω l he (alg p C s n F ω l)
  have h := (lift rep shift p C s ℂ _ (meas p C s n F ω l hm) b.1).2
  rw [word p C s n F ω l (cond gauss p C s), b.2] at h
  exact h

theorem RegSubstitution_of_approximation (evals : RegEvaluatedStatement)
    (sample : RegSampleSiteStatement) (approx : RegApproximationStatement)
    (constant : RegConstantStatement) (linear : RegLinearRewriteStatement)
    (word : RegWordIntegralStatement) : RegSubstitutionStatement := by
  intro gauss rep shift gauge bl p C s n F ω M hex facts
  obtain ⟨_,hf,hc,_,hg,_⟩ := facts
  have hp : IsProbabilityMeasure (regLaw p s) := ((sample rep p C s).2 (regShift p s)).2.2.2.1
  have h := evals gauss rep shift p C s n F ω hex hc.1
  have a := approx gauss rep shift gauge bl p C s ω
  refine ⟨constant p C s n F ω M hp h hf, a.1, ?_⟩
  rw [linear p C s n F ω M hp h hg]
  have hw : regBounded (fun x : RegObs s.U => regCenterTest p s F x.2) (2*M) :=
    ⟨hc.1.comp measurable_snd, hc.2.1, fun x => hc.2.2 x.2⟩
  have nn : 0 ≤ regRate p C ω * Real.sqrt (regB s) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact (word _ _ n M _ _ _ hw nn a.2).trans_eq (mul_assoc _ _ _).symm

end Parisi
