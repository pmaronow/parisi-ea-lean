module
public import Parisi.Maxima.Statements.Transport

namespace Parisi.Maxima.Proofs

open MeasureTheory

private theorem maxVal_continuous_aux (T : Type) [Fintype T] [Nonempty T] :
    Continuous (Parisi.Local.maxVal (I := T)) := by
  unfold Parisi.Local.maxVal
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun v _ => continuous_apply v)

private theorem maxVal_measurable_aux (T : Type) [Fintype T] [Nonempty T] :
    Measurable (Parisi.Local.maxVal (I := T)) :=
  (maxVal_continuous_aux T).measurable

public theorem MaximaFiniteMax : Parisi.MaximaFiniteMaxStatement := by
  intro Ω T _ _ _ P X hX hint
  refine ⟨maxVal_measurable_aux T, ?_⟩
  have hsum : Integrable (fun x => ∑ v, ‖X x v‖) P.toMeasure :=
    integrable_finsetSum _ (fun v _ => (hint v).norm)
  refine Integrable.mono' hsum ?_ ?_
  · exact ((maxVal_measurable_aux T).comp hX).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X x)
    have hmax : Parisi.Local.maxVal (X x) = X x i := by
      unfold Parisi.Local.maxVal
      exact hi
    show ‖Parisi.Local.maxVal (X x)‖ ≤ ∑ v, ‖X x v‖
    rw [hmax]
    exact Finset.single_le_sum (f := fun v => ‖X x v‖) (fun v _ => norm_nonneg _)
      (Finset.mem_univ i)

end Parisi.Maxima.Proofs
