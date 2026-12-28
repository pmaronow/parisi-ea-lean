module
public import Parisi.Quenched.Statements.Transfer
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory

namespace Parisi

private lemma signed_test_integrable (g : C(Signed, ℝ)) (ν : Law Signed) :
    Integrable g ν.toMeasure :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma eval_factor_continuous {k n : ℕ} (j : Fin n → Fin k)
    (f : Fin n → C(Signed, ℝ)) (m : Fin n) :
    Continuous fun M : Fin k → Law Signed => ∫ x, f m x ∂(M (j m)).toMeasure :=
  (ProbabilityMeasure.continuous_integral_continuousMap (f m)).comp (continuous_apply (j m))

public theorem QuenchedEvalTest : QuenchedEvalTestStatement := by
  intro k n j f
  refine ⟨fun m ν => signed_test_integrable (f m) ν, ?_⟩
  show Continuous fun M : Fin k → Law Signed => ∏ m, ∫ x, f m x ∂(M (j m)).toMeasure
  exact continuous_finsetProd Finset.univ (fun m _ => eval_factor_continuous j f m)

end Parisi

namespace Parisi.Quenched.Proofs

public theorem QuenchedEvalTest : Parisi.QuenchedEvalTestStatement :=
  Parisi.QuenchedEvalTest

end Parisi.Quenched.Proofs
