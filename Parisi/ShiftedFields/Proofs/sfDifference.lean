module
public import Parisi.ShiftedFields.Statements.Variation

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory

variable {Y : Type} [MeasurableSpace Y]

private lemma sfDifference_core (Q P : Measure Y) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (f : Y → ℝ) (hQ : Integrable f Q) (hP : Integrable f P) :
    Integrable (fun x => Parisi.sfGap Q P x * f x) (Q + P) ∧
      (∫ x, Parisi.sfGap Q P x * f x ∂(Q + P)) = (∫ x, f x ∂Q) - ∫ x, f x ∂P := by
  have hQa : Q ≪ Q + P :=
    Measure.AbsolutelyContinuous.add_right Measure.AbsolutelyContinuous.rfl P
  have hPa : P ≪ Q + P :=
    Measure.AbsolutelyContinuous.add_right' Measure.AbsolutelyContinuous.rfl Q
  have hA : Integrable (fun x => (Q.rnDeriv (Q + P) x).toReal * f x) (Q + P) :=
    (integrable_toReal_rnDeriv_mul_iff hQa).2 hQ
  have hB : Integrable (fun x => (P.rnDeriv (Q + P) x).toReal * f x) (Q + P) :=
    (integrable_toReal_rnDeriv_mul_iff hPa).2 hP
  refine ⟨?_, ?_⟩
  · simp only [Parisi.sfGap, sub_mul]
    exact hA.sub hB
  · simp only [Parisi.sfGap, sub_mul]
    rw [integral_sub hA hB, integral_toReal_rnDeriv_mul hQa, integral_toReal_rnDeriv_mul hPa]

public theorem sfDifference : Parisi.sfDifferenceStatement := by
  unfold Parisi.sfDifferenceStatement
  intro Y _ Q P _ _ f hQ hP
  exact sfDifference_core Q P f hQ hP

end Parisi.ShiftedFields.Proofs
