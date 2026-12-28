module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open MeasureTheory
open scoped Classical

private lemma boltzmann_real_apply {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (H : X → ℝ) (E : Set X) :
    (Parisi.boltzmann H).toMeasure.real E =
      (∑ σ, if σ ∈ E then Real.exp (H σ) else 0) / ∑ σ, Real.exp (H σ) := by
  have hZ : 0 < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hnn : ∀ x, 0 ≤ Real.exp (H x) / ∑ y, Real.exp (H y) :=
    fun x => div_nonneg (Real.exp_pos _).le hZ.le
  have hmeas : (Parisi.boltzmann H).toMeasure E =
      ∑ x, E.indicator (fun y => ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z))) x :=
    PMF.toMeasure_apply_fintype _ E
  have hfin : ∀ x ∈ (Finset.univ : Finset X),
      E.indicator (fun y => ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z))) x ≠ ⊤ := by
    intro x _
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hx]
      exact ENNReal.zero_ne_top
  rw [measureReal_def, hmeas, ENNReal.toReal_sum hfin, Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x ∈ E
  · simp only [Set.indicator_of_mem hx, hx, ↓reduceIte]
    exact ENNReal.toReal_ofReal (hnn x)
  · simp only [Set.indicator_of_notMem hx, hx, ↓reduceIte, ENNReal.toReal_zero, zero_div]

public theorem PPNEventWeight : Parisi.PPNEventWeightStatement := by
  intro d L H E
  unfold Parisi.partition
  exact boltzmann_real_apply H E

end Parisi.PinProducts.Proofs
