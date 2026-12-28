module
public import Parisi.MomentBound.Statements.Law

namespace Parisi.MomentBound.Proofs

open MeasureTheory ProbabilityTheory

private theorem cond_singleton_real_eq_zero {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (E : Set X) {x : X} (hx : x ∉ E) :
    (cond μ E).real {x} = 0 := by
  have hdisj : E ∩ {x} = ∅ := Disjoint.inter_eq (Set.disjoint_singleton_right.mpr hx)
  rw [measureReal_def, cond_apply' (measurableSet_singleton x), hdisj, measure_empty,
    mul_zero, ENNReal.toReal_zero]

public theorem MbSupport : Parisi.MbSupportStatement := by
  intro d L G B hpos q hmass
  have hμ : G.toMeasure (Parisi.pinEvent B) ≠ 0 := by
    intro h
    rw [measureReal_def, h] at hpos
    simp at hpos
  have hpin : Parisi.pinned G B
      = ⟨cond G.toMeasure (Parisi.pinEvent B), cond_isProbabilityMeasure hμ⟩ := by
    set_option linter.deprecated false in
    exact dif_neg hμ
  unfold Parisi.mbMass at hmass
  rw [hpin] at hmass
  change (cond G.toMeasure (Parisi.pinEvent B)).real {q.1}
    * (cond G.toMeasure (Parisi.pinEvent B)).real {q.2} ≠ 0 at hmass
  constructor
  · by_contra hx
    apply hmass
    rw [cond_singleton_real_eq_zero _ _ hx, zero_mul]
  · by_contra hx
    apply hmass
    rw [cond_singleton_real_eq_zero _ _ hx, mul_zero]

end Parisi.MomentBound.Proofs
