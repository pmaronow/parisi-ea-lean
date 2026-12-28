module
public import Parisi.RetentionIdentity.Statements.Edges

open MeasureTheory

namespace Parisi.RetentionIdentity.Proofs

private theorem edgeSign_eq_of_val {V : Type} (σ : Parisi.Spin V) {i j : V}
    (e : Parisi.Edge V) (he : e.val = s(i, j)) :
    Parisi.edgeSign σ e = Parisi.sign (σ i) * Parisi.sign (σ j) := by
  unfold Parisi.edgeSign
  rw [he]
  rfl

public theorem riSpinSumStep : Parisi.riSpinSumStepStatement := by
  intro hK _ V _ _ p K i j e he z
  unfold Parisi.Contracts.SpinKernelStatement at hK
  have hsingle : ∀ σ : Parisi.Spin V,
      (Parisi.boltzmann (Parisi.profileEnergy p K z)).toMeasure.real {σ} =
        Real.exp (Parisi.profileEnergy p K z σ) / Parisi.partition (Parisi.profileEnergy p K z) :=
    (hK.1 V (Parisi.profileEnergy p K z)).2.2.1
  have hreal : (Parisi.profileKernel p K).realized z =
      Parisi.boltzmann (Parisi.profileEnergy p K z) := rfl
  have hint : Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ i) * Parisi.sign (σ j))
      (Parisi.boltzmann (Parisi.profileEnergy p K z)).toMeasure :=
    Integrable.of_finite
  unfold Parisi.twoPoint
  rw [hreal, integral_fintype hint]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, hsingle σ, edgeSign_eq_of_val σ e he]
  rfl

end Parisi.RetentionIdentity.Proofs
