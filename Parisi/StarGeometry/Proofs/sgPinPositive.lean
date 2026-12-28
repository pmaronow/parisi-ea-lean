module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory Parisi

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma boltzmann_singleton_apply (H : Spin V → ℝ) (σ : Spin V) :
    (boltzmann H).toMeasure {σ} = ENNReal.ofReal (Real.exp (H σ) / ∑ y, Real.exp (H y)) := by
  unfold boltzmann
  rw [Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ), PMF.ofFintype_apply]

private lemma boltzmann_partition_pos (H : Spin V → ℝ) :
    0 < ∑ y : Spin V, Real.exp (H y) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma boltzmann_const_true_pos (H : Spin V → ℝ) :
    (boltzmann H).toMeasure {fun _ => true} ≠ 0 := by
  rw [boltzmann_singleton_apply]
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (Real.exp_pos _) (boltzmann_partition_pos H))).ne'

private lemma boltzmann_pinEvent_ne_zero (H : Spin V → ℝ) (B : Finset V) :
    (boltzmann H).toMeasure (pinEvent B) ≠ 0 := by
  have hsub : ({fun _ => true} : Set (Spin V)) ⊆ pinEvent B := by
    intro σ hσ
    rw [Set.mem_singleton_iff] at hσ
    subst hσ
    intro x _
    rfl
  intro h
  apply boltzmann_const_true_pos H
  exact le_antisymm ((measure_mono hsub).trans h.le) zero_le

public theorem sgPinPositive : Parisi.sgPinPositiveStatement := by
  intro V Ω _ _ K ω B
  exact boltzmann_pinEvent_ne_zero (K.hamiltonian ω) B

end Parisi.StarGeometry.Proofs
