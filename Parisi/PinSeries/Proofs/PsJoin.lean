module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_pi (K : Type) [Fintype K] :
    (Parisi.iid K).toMeasure = Measure.pi fun _ : K => gaussianReal 0 1 := by
  change Measure.infinitePi (fun _ : K => gaussianReal 0 1) = _
  exact Measure.infinitePi_eq_pi (fun _ : K => gaussianReal 0 1)

private lemma sumElim_eq_symm (I J : Type) :
    (fun a : (I → ℝ) × (J → ℝ) => Sum.elim a.1 a.2) =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm := by
  funext a
  funext x
  rcases x with x | x <;> rfl

public theorem PsJoin : Parisi.PsJoinStatement := by
  intro I J _ _
  rw [iid_toMeasure_eq_pi I, iid_toMeasure_eq_pi J, iid_toMeasure_eq_pi (I ⊕ J),
    sumElim_eq_symm I J]
  exact measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => gaussianReal 0 1)

end Parisi.PinSeries.Proofs
