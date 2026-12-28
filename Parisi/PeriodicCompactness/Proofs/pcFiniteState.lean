module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory

private theorem finiteGibbsState_real_atom {V : Type} [Fintype V] [DecidableEq V]
    (ω : SpinGlass.Disorder V) (σ : V → Bool) :
    (SpinGlass.finiteGibbsState ω : Measure (V → Bool)).real {σ} =
      Real.exp (SpinGlass.finiteExponent ω σ) / SpinGlass.finitePartition ω := by
  have h := SpinGlass.integral_finiteGibbsState ω
    (Set.indicator ({σ} : Set (V → Bool)) (1 : (V → Bool) → ℝ))
  rw [integral_indicator_one (measurableSet_singleton σ)] at h
  rw [h, SpinGlass.finiteGibbsMean]
  congr 1
  rw [Finset.sum_eq_single σ]
  · rw [Set.indicator_of_mem (Set.mem_singleton σ), Pi.one_apply, mul_one]
  · intro τ _ hτ
    rw [Set.indicator_of_notMem (fun hm => hτ (Set.mem_singleton_iff.mp hm)), mul_zero]
  · intro hσ
    simp at hσ

private theorem finitePartition_eq_partition {V : Type} [Fintype V] [DecidableEq V]
    (ω : SpinGlass.Disorder V) :
    SpinGlass.finitePartition ω = Parisi.partition (SpinGlass.finiteExponent ω) := by
  unfold SpinGlass.finitePartition Parisi.partition
  convert rfl

public theorem pcFiniteState : Parisi.pcFiniteStateStatement := by
  unfold Parisi.pcFiniteStateStatement
  intro hK V _ _ ω
  unfold Parisi.Contracts.SpinKernelStatement at hK
  apply ProbabilityMeasure.toMeasure_injective
  rw [MeasureTheory.ext_iff_measureReal_singleton]
  intro σ
  rw [finiteGibbsState_real_atom, (hK.1 V (SpinGlass.finiteExponent ω)).2.2.1 σ,
    finitePartition_eq_partition]

end Parisi.PeriodicCompactness.Proofs
