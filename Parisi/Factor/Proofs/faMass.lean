module
public import Parisi.Factor.Statements.Law

namespace Parisi.Factor.Proofs

open MeasureTheory

private theorem boltzmann_real_singleton {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    (Parisi.boltzmann H).toMeasure.real {x} = Real.exp (H x) / ∑ y, Real.exp (H y) := by
  have hnn : 0 ≤ Real.exp (H x) / ∑ y, Real.exp (H y) :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ => (Real.exp_pos _).le)
  have hm : (Parisi.boltzmann H).toMeasure {x} =
      ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) := by
    unfold Parisi.boltzmann
    exact PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)
  rw [measureReal_def, hm, ENNReal.toReal_ofReal hnn]

public theorem faMass : Parisi.faMassStatement := by
  intro V _ _ p K z σ
  show (Parisi.boltzmann (Parisi.profileEnergy p K z)).toMeasure.real {σ} =
    Parisi.Local.spinWeight (Parisi.amplitudes p K) z σ
  rw [boltzmann_real_singleton]
  rfl

end Parisi.Factor.Proofs
