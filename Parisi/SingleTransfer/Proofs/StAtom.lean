module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

private theorem pinEvent_empty_eq_univ {V : Type} :
    Parisi.pinEvent (∅ : Finset V) = Set.univ := by
  ext σ
  simp [Parisi.pinEvent]

private theorem boltzmann_real_singleton {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure.real {σ} =
      Real.exp (H σ) / ∑ y, Real.exp (H y) := by
  have hnn : 0 ≤ Real.exp (H σ) / ∑ y, Real.exp (H y) :=
    div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun y _ => Real.exp_nonneg _)
  rw [MeasureTheory.measureReal_def]
  unfold Parisi.boltzmann
  rw [MeasureTheory.Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton σ),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

private theorem conditionPlus_empty_real_singleton {V Ω : Type} [Fintype V] [DecidableEq V]
    (K : Parisi.SpinKernel V Ω) (e : Ω) (σ : Parisi.Spin V) :
    ((K.conditionPlus ∅ e).toMeasure).real {σ} = ((K.realized e).toMeasure).real {σ} := by
  have hne : ¬ (K.realized e).toMeasure (Parisi.pinEvent (∅ : Finset V)) = 0 := by
    rw [pinEvent_empty_eq_univ, MeasureTheory.measure_univ]
    exact one_ne_zero
  have hcp : (K.conditionPlus ∅ e).toMeasure =
      ProbabilityTheory.cond (K.realized e).toMeasure (Parisi.pinEvent (∅ : Finset V)) := by
    simp only [Parisi.SpinKernel.conditionPlus, Parisi.pinned, hne, ↓reduceDIte,
      MeasureTheory.ProbabilityMeasure.coe_mk]
  rw [hcp, pinEvent_empty_eq_univ, ProbabilityTheory.cond_univ]

public theorem StAtom : Parisi.StAtomStatement := by
  intro p d L s
  unfold Parisi.ST.atomId
  intro e σ
  rw [conditionPlus_empty_real_singleton, Parisi.SpinKernel.realized,
    boltzmann_real_singleton]
  rfl

end Parisi.SingleTransfer.Proofs
