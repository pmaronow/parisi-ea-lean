module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private theorem plZip_measurePreserving (V : Type) [Fintype V] :
    MeasurePreserving (fun (z : V ⊕ V → ℝ) (y : V) => (z (.inl y), z (.inr y)))
      (Measure.pi fun _ : V ⊕ V => Parisi.standard)
      (Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard) := by
  have : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : V ⊕ V => ℝ)
      (Measure.pi fun _ : V ⊕ V => Parisi.standard)
      ((Measure.pi fun _ : V => Parisi.standard).prod
        (Measure.pi fun _ : V => Parisi.standard)) :=
    measurePreserving_sumPiEquivProdPi _
  have h2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ V)
      (Measure.pi fun _ : V => Parisi.standard.prod Parisi.standard)
      ((Measure.pi fun _ : V => Parisi.standard).prod
        (Measure.pi fun _ : V => Parisi.standard)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ V
      (fun _ => Parisi.standard) (fun _ => Parisi.standard)
  exact h2.symm.comp h1

public theorem plZipLaw : Parisi.plZipLawStatement := by
  unfold Parisi.plZipLawStatement Parisi.plZipStatement
  intro hIid V _
  rw [hIid (Parisi.plTwin V)]
  exact plZip_measurePreserving V

end Parisi.PinLikelihood.Proofs
