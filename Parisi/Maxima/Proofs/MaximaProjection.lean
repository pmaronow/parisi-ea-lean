module
public import Parisi.Maxima.Statements.Transport

namespace Parisi.Maxima.Proofs

open MeasureTheory

public theorem MaximaProjection : Parisi.MaximaProjectionStatement := by
  intro Ω T _ P F hmeas hF Q v
  have hQ : Q.toMeasure = P.toMeasure.map (Parisi.maximaCenter P F) := rfl
  have hfunEq : (fun x => Parisi.maximaCenter P F x v)
      = fun x => F v x - ∫ y, F v y ∂P.toMeasure := rfl
  have hint : Integrable (fun x => Parisi.maximaCenter P F x v) P.toMeasure := by
    rw [hfunEq]
    exact (hF v).sub (integrable_const _)
  have hg : AEStronglyMeasurable (fun z : T → ℝ => z v)
      (P.toMeasure.map (Parisi.maximaCenter P F)) :=
    (measurable_pi_apply v).aestronglyMeasurable
  have hmap : Integrable (fun z : T → ℝ => z v)
      (P.toMeasure.map (Parisi.maximaCenter P F)) :=
    (integrable_map_measure hg hmeas.aemeasurable).2 hint
  have hmean : ∫ x, Parisi.maximaCenter P F x v ∂P.toMeasure = 0 := by
    rw [hfunEq, integral_sub (hF v) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact hmap
  · rw [hQ, integral_map hmeas.aemeasurable (measurable_pi_apply v).aestronglyMeasurable]
    exact hmean

end Parisi.Maxima.Proofs
