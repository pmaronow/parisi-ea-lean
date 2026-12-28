module
public import Parisi.StarGeometry.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory

namespace Parisi.StarGeometry.Proofs

private theorem sgWeight_measurable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (H : Ω → Parisi.Spin V → ℝ) (hH : ∀ s, Measurable (fun ω => H ω s)) (σ : Parisi.Spin V) :
    Measurable (fun ω => ENNReal.ofReal (Real.exp (H ω σ) / ∑ y, Real.exp (H ω y))) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (Real.measurable_exp.comp (hH σ)).div
    (Finset.measurable_sum _ fun y _ => Real.measurable_exp.comp (hH y))

private theorem sgIndicator_measurable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (H : Ω → Parisi.Spin V → ℝ) (hH : ∀ s, Measurable (fun ω => H ω s))
    (A : Set (Parisi.Spin V)) :
    Measurable (fun ω => ∑ σ, A.indicator
      (fun τ => ENNReal.ofReal (Real.exp (H ω τ) / ∑ y, Real.exp (H ω y))) σ) := by
  refine Finset.measurable_sum _ fun σ _ => ?_
  by_cases hσ : σ ∈ A
  · simp only [Set.indicator_of_mem hσ]
    exact sgWeight_measurable H hH σ
  · simp only [Set.indicator_of_notMem hσ]
    exact measurable_const

private theorem sgBoltzmann_apply {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (A : Set (Parisi.Spin V)) :
    (Parisi.boltzmann H).toMeasure A =
      ∑ σ, A.indicator
        (fun τ => ENNReal.ofReal (Real.exp (H τ) / ∑ y, Real.exp (H y))) σ := by
  unfold Parisi.boltzmann
  exact PMF.toMeasure_apply_fintype _ A

public theorem sgGibbsMeas : Parisi.sgGibbsMeasStatement := by
  intro V Ω _ _ _ K hH
  have hcoe : Measurable (fun z => (K.realized z).toMeasure) := by
    refine Measure.measurable_of_measurable_coe _ (fun A _ => ?_)
    show Measurable (fun z => (K.realized z).toMeasure A)
    have hfun : (fun z => (K.realized z).toMeasure A) = fun z => ∑ σ, A.indicator
        (fun τ => ENNReal.ofReal (Real.exp (K.hamiltonian z τ) /
          ∑ y, Real.exp (K.hamiltonian z y))) σ :=
      funext fun z => sgBoltzmann_apply (K.hamiltonian z) A
    rw [hfun]
    exact sgIndicator_measurable K.hamiltonian hH A
  exact hcoe.subtype_mk (h := fun z => (K.realized z).2)

end Parisi.StarGeometry.Proofs
