module
public import Parisi.Branch.Statements.Split

open MeasureTheory ProbabilityTheory

namespace Parisi.Branch.Proofs

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  unfold Parisi.iid
  exact Measure.infinitePi_eq_pi _

private lemma reindex_fun_eq {I J : Type} [Fintype I] [Fintype J] (e : I → J)
    (he : Function.Bijective e) :
    (fun z : J → ℝ => fun i : I => z (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) (Equiv.ofBijective e he).symm) := by
  funext z i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

public theorem BranchReindex : Parisi.BranchReindexStatement := by
  intro I J _ _ e he
  rw [iid_toMeasure_eq_pi J, iid_toMeasure_eq_pi I, reindex_fun_eq e he]
  exact measurePreserving_piCongrLeft (fun _ : I => gaussianReal 0 1)
    (Equiv.ofBijective e he).symm

end Parisi.Branch.Proofs
