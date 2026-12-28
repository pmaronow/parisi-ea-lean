module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.ST

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (iid I).toMeasure = Measure.pi fun _ : I => gaussianReal 0 1 := by
  have h : (iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl
  rw [h]
  exact Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

private lemma st_mu_eq_pi (d : Dim) (L : Side) :
    Parisi.ST.μ d L = Measure.pi fun _ : Parisi.ST.Col d L => gaussianReal 0 1 := by
  classical
  exact iid_toMeasure_eq_pi (Parisi.ST.Col d L)

private lemma roLaw_eq_pi (d : Dim) (L : Side) :
    Parisi.ST.roLaw d L = (Measure.pi fun _ : Parisi.ST.Col d L => gaussianReal 0 1).prod
      (Measure.pi fun _ : Parisi.ST.Col d L => gaussianReal 0 1) := by
  unfold Parisi.ST.roLaw
  rw [st_mu_eq_pi]

private lemma roPack_eq_symm (d : Dim) (L : Side) :
    Parisi.ST.roPack (d := d) (L := L) =
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Parisi.ST.RoIndex d L => ℝ).symm := rfl

private lemma roUnpack_eq_fwd (d : Dim) (L : Side) :
    Parisi.ST.roUnpack (d := d) (L := L) =
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Parisi.ST.RoIndex d L => ℝ) := rfl

public theorem StRoPack : Parisi.StRoPackStatement := by
  unfold Parisi.StRoPackStatement
  intro d L
  have hL := roLaw_eq_pi d L
  have hI : (iid (Parisi.ST.RoIndex d L)).toMeasure =
      Measure.pi fun _ : Parisi.ST.RoIndex d L => gaussianReal 0 1 :=
    iid_toMeasure_eq_pi _
  refine ⟨?_, ?_⟩
  · rw [hL, hI, roPack_eq_symm]
    exact measurePreserving_sumPiEquivProdPi_symm (fun _ : Parisi.ST.RoIndex d L => gaussianReal 0 1)
  · rw [hL, hI, roUnpack_eq_fwd]
    exact measurePreserving_sumPiEquivProdPi (fun _ : Parisi.ST.RoIndex d L => gaussianReal 0 1)

end Parisi.SingleTransfer.Proofs
