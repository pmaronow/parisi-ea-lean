module
public import Parisi.PinCoefficients.Statements.Grid
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma boltzmann_integral_eq {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (H F : X → ℝ) :
    ∫ x, F x ∂(Parisi.boltzmann H).toMeasure =
      (∑ x, F x * Real.exp (H x)) / ∑ x, Real.exp (H x) := by
  have hS : (0:ℝ) < ∑ y, Real.exp (H y) :=
    Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  unfold Parisi.boltzmann
  rw [Measure.coe_toProbabilityMeasure, PMF.integral_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [PMF.ofFintype_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hS.le)]
  ring

public theorem PCGridBoltzmann : Parisi.PCGridBoltzmannStatement := by
  unfold Parisi.PCGridBoltzmannStatement
  intro p d L B i F e
  exact boltzmann_integral_eq _ F

end Parisi.PinCoefficients.Proofs
