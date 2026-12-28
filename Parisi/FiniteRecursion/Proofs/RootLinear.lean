module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory

private theorem normal_toMeasure_eq :
    Parisi.FiniteRecursion.normal.toMeasure = gaussianReal 0 1 :=
  rfl

private theorem std_integrable_id :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

private theorem std_integral_id :
    (∫ x, x ∂(gaussianReal 0 1)) = 0 := by
  rw [integral_id_gaussianReal]

public theorem RootLinear : Parisi.FiniteRecursion.RootLinearStatement := by
  intro p r q h
  rw [normal_toMeasure_eq]
  have hint : Integrable (fun x : ℝ => h + Real.sqrt (Parisi.FiniteRecursion.rootVar p q) * x)
      (gaussianReal 0 1) :=
    (integrable_const h).add (std_integrable_id.const_mul _)
  constructor
  · exact hint
  · show (∫ x, (h + Real.sqrt (Parisi.FiniteRecursion.rootVar p q) * x) ∂(gaussianReal 0 1)) = h
    rw [integral_add (integrable_const h) (std_integrable_id.const_mul _), integral_const,
      integral_const_mul, std_integral_id]
    simp

end Parisi.FiniteRecursion.Proofs
