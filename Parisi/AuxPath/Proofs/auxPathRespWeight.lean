module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

private theorem pinEvent_empty_eq_univ {V : Type} :
    Parisi.pinEvent (∅ : Finset V) = Set.univ := by
  ext σ
  simp [Parisi.pinEvent]

private theorem boltzmann_singleton_eq {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    (Parisi.boltzmann H).toMeasure {σ} =
      ENNReal.ofReal (Real.exp (H σ) / Parisi.partition H) := by
  show (PMF.ofFintype (fun x => ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)))
    _).toMeasure {σ} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ), PMF.ofFintype_apply]
  rfl

private theorem partition_nonneg_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) : 0 ≤ Parisi.partition H := by
  unfold Parisi.partition
  exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

public theorem auxPathRespWeight : Parisi.auxPathRespWeightStatement := by
  intro V _ _ H σ
  have hne : (Parisi.boltzmann H).toMeasure (Parisi.pinEvent (∅ : Finset V)) ≠ 0 := by
    rw [pinEvent_empty_eq_univ, measure_univ]
    exact one_ne_zero
  have hpin : (Parisi.pinned (Parisi.boltzmann H) ∅).toMeasure
      = cond (Parisi.boltzmann H).toMeasure (Parisi.pinEvent (∅ : Finset V)) := by
    simp [Parisi.pinned, hne]
  rw [hpin, pinEvent_empty_eq_univ, cond_univ, measureReal_def, boltzmann_singleton_eq,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (partition_nonneg_aux H))]

end Parisi.AuxPath.Proofs
