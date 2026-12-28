module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory

private theorem iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  unfold Parisi.iid
  exact Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

private theorem regIndependent_aux : Parisi.RegIndependentStatement := by
  intro I J _ _
  unfold Parisi.regSplit
  rw [iid_toMeasure_eq_pi (I ⊕ J), iid_toMeasure_eq_pi I, iid_toMeasure_eq_pi J]
  exact measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => gaussianReal 0 1)

public theorem RegIndependent : Parisi.RegIndependentStatement :=
  regIndependent_aux

end Parisi.Regression.Proofs
