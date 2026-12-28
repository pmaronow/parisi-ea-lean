module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

private theorem sumExp_pos_aux {V : Type} [Fintype V] [DecidableEq V] (H : Parisi.Spin V → ℝ) :
    0 < ∑ y : Parisi.Spin V, Real.exp (H y) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem atom_boltzmann_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (σ : Parisi.Spin V) :
    Parisi.PC.Mom.atom σ (Parisi.boltzmann H) = Real.exp (H σ) / Parisi.partition H := by
  have hnn : 0 ≤ Real.exp (H σ) / ∑ y, Real.exp (H y) :=
    (div_pos (Real.exp_pos _) (sumExp_pos_aux H)).le
  have hsing : MeasurableSet ({σ} : Set (Parisi.Spin V)) := measurableSet_singleton σ
  unfold Parisi.PC.Mom.atom
  rw [MeasureTheory.measureReal_def]
  unfold Parisi.boltzmann
  rw [MeasureTheory.Measure.coe_toProbabilityMeasure]
  rw [PMF.toMeasure_apply_singleton _ _ hsing, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal hnn

public theorem PCMomBoltzmann : Parisi.PCMomBoltzmannStatement := by
  unfold Parisi.PCMomBoltzmannStatement
  intro V _ _ H
  exact ⟨sumExp_pos_aux H, fun σ => atom_boltzmann_aux H σ⟩

end Parisi.PinCoefficients.Proofs
