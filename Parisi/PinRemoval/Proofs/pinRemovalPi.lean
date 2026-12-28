module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

public theorem pinRemovalPi : Parisi.pinRemovalPiStatement := by
  unfold Parisi.pinRemovalPiStatement
  intro X _ _ _ G n f
  have hint : Integrable f (Measure.pi (fun _ : Fin n => G.toMeasure)) :=
    Integrable.of_finite
  refine ⟨hint, ?_⟩
  rw [integral_fintype hint]
  unfold Parisi.PinRemoval.testSum Parisi.PinRemoval.joint
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

end Parisi.PinRemoval.Proofs
