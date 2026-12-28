module
public import Parisi.Brascamp.Statements.Approximation

namespace Parisi.Brascamp.Proofs

open MeasureTheory

private theorem blMollify_comp_blRaw_eq (I : Type) [Fintype I] (r : ℝ)
    (f : (I → ℝ) → ℝ) :
    Parisi.blMollify r f ∘ Parisi.blRaw I =
      FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.mollify
        (volume : Measure (EuclideanSpace ℝ I)) (r / 2) (f ∘ Parisi.blRaw I) := by
  funext x
  simp [Parisi.blMollify]

public theorem blMollifyLip : Parisi.blMollifyLipStatement := by
  intro I _ r f K hr hf
  have hr2 : 0 < r / 2 := half_pos hr
  have key := blMollify_comp_blRaw_eq I r f
  rw [key]
  exact FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.lipschitzWith_mollify
    (volume : Measure (EuclideanSpace ℝ I)) hr2 hf

end Parisi.Brascamp.Proofs
