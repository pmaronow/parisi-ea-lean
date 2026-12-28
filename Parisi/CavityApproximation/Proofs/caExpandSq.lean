module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma caExpandSq_sq_eq {X : Type} (f g : X → ℝ) :
    (fun y => (f y - g y)^2) =
      fun y => (f y * f y - 2 * (f y * g y)) + g y * g y := by
  funext y
  ring

public theorem caExpandSq : Parisi.caExpandSqStatement := by
  intro X _ μ f g hff hfg hgg
  have hsub : Integrable (fun y => f y * f y - 2 * (f y * g y)) μ :=
    hff.sub (hfg.const_mul 2)
  have hint : Integrable (fun y => (f y * f y - 2 * (f y * g y)) + g y * g y) μ :=
    hsub.add hgg
  refine ⟨?_, ?_⟩
  · rw [caExpandSq_sq_eq f g]
    exact hint
  · rw [caExpandSq_sq_eq f g, integral_add hsub hgg, integral_sub hff (hfg.const_mul 2),
      integral_const_mul]

end Parisi.CavityApproximation.Proofs
