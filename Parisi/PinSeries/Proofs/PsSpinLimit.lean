module
public import Parisi.PinSeries.Statements.Limit

namespace Parisi.PinSeries.Proofs

open MeasureTheory Filter Topology

private lemma boltzmann_real_singleton {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    (boltzmann H).toMeasure.real {x} = Real.exp (H x) / ∑ y, Real.exp (H y) := by
  have hpos : (0 : ℝ) < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hnn : 0 ≤ Real.exp (H x) / ∑ y, Real.exp (H y) :=
    (div_pos (Real.exp_pos _) hpos).le
  have key : (boltzmann H).toMeasure {x} =
      ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) := by
    unfold boltzmann
    exact PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)
  rw [measureReal_def, key, ENNReal.toReal_ofReal hnn]

private lemma partition_tendsto {X : Type} [Fintype X] [Nonempty X]
    (H : ℕ → X → ℝ) (h : X → ℝ) (hH : ∀ x, Tendsto (fun r => H r x) atTop (𝓝 (h x))) :
    Tendsto (fun r => ∑ y, Real.exp (H r y)) atTop (𝓝 (∑ y, Real.exp (h y))) ∧
      0 < ∑ y, Real.exp (h y) := by
  have hexp : ∀ y, Tendsto (fun r => Real.exp (H r y)) atTop (𝓝 (Real.exp (h y))) :=
    fun y => (Real.continuous_exp.tendsto _).comp (hH y)
  refine ⟨tendsto_finsetSum _ (fun y _ => hexp y), ?_⟩
  exact Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty

public theorem PsSpinLimit : Parisi.PsSpinLimitStatement := by
  intro _ d L H h hH σ
  simp only [boltzmann_real_singleton]
  have hexp : Tendsto (fun r => Real.exp (H r σ)) atTop (𝓝 (Real.exp (h σ))) :=
    (Real.continuous_exp.tendsto _).comp (hH σ)
  obtain ⟨hZ, hpos⟩ := partition_tendsto H h hH
  exact hexp.div hZ hpos.ne'

end Parisi.PinSeries.Proofs
