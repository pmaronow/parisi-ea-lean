module
public import Parisi.Maxima.Statements.Increments

namespace Parisi.Maxima.Proofs

open MeasureTheory

private lemma centered_diff_eq {Ω T : Type} [MeasurableSpace Ω] (P : Law Ω)
    (F : T → Ω → ℝ) (v w : T)
    (hv : Integrable (F v) P.toMeasure) (hw : Integrable (F w) P.toMeasure) (x : Ω) :
    maximaCenter P F x v - maximaCenter P F x w =
      (F v x - F w x) - ∫ y, (F v y - F w y) ∂P.toMeasure := by
  have hint : ∫ y, (F v y - F w y) ∂P.toMeasure =
      (∫ y, F v y ∂P.toMeasure) - ∫ y, F w y ∂P.toMeasure :=
    integral_sub hv hw
  unfold maximaCenter
  rw [hint]
  ring

public theorem MaximaDifference : Parisi.MaximaDifferenceStatement := by
  intro Ω T _ P F v w hv hw
  refine ⟨fun x => centered_diff_eq P F v w hv hw x, fun h x => ?_⟩
  have hdiff : ∀ y, F v y - F w y = F v x - F w x := fun y =>
    sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm (h y x) (sq_nonneg _)))
  have hmean : ∫ y, (F v y - F w y) ∂P.toMeasure = F v x - F w x := by
    rw [show (fun y => F v y - F w y) = fun _ => F v x - F w x from funext hdiff]
    simp
  have key := centered_diff_eq P F v w hv hw x
  rw [hmean, sub_self] at key
  exact sub_eq_zero.mp key

end Parisi.Maxima.Proofs
