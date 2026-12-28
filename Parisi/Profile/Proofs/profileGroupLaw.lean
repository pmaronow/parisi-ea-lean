module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

theorem iid_toMeasure_eq_pi_gauss (I : Type) [Fintype I] :
    (iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) :=
  Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

theorem pi_groupLaw_finite (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (fun z : (Unit ⊕ (I ⊕ J)) → ℝ =>
      (z (Sum.inl ()), (fun i => z (Sum.inr (Sum.inl i))), fun j => z (Sum.inr (Sum.inr j))))
      (Measure.pi (fun _ : Unit ⊕ (I ⊕ J) => gaussianReal 0 1))
      ((gaussianReal 0 1).prod
        ((Measure.pi (fun _ : I => gaussianReal 0 1)).prod
          (Measure.pi (fun _ : J => gaussianReal 0 1)))) := by

  have hA := measurePreserving_sumPiEquivProdPi (X := fun _ : Unit ⊕ (I ⊕ J) => ℝ)
    (ι := Unit) (ι' := I ⊕ J) (fun _ => gaussianReal 0 1)

  have hB := measurePreserving_piUnique (X := fun _ : Unit => ℝ) (fun _ => gaussianReal 0 1)

  have hC := measurePreserving_sumPiEquivProdPi (X := fun _ : I ⊕ J => ℝ)
    (ι := I) (ι' := J) (fun _ => gaussianReal 0 1)
  have step1 := (hB.prod (MeasurePreserving.id (Measure.pi (fun _ : I ⊕ J => gaussianReal 0 1))))
  have step2 := ((MeasurePreserving.id (gaussianReal 0 1)).prod hC)
  exact step2.comp (step1.comp hA)

public theorem profileGroupLaw : Parisi.profileGroupLawStatement := by
  unfold Parisi.profileGroupLawStatement
  intro I J _ _
  rw [iid_toMeasure_eq_pi_gauss (Unit ⊕ (I ⊕ J)), iid_toMeasure_eq_pi_gauss I,
    iid_toMeasure_eq_pi_gauss J]
  exact pi_groupLaw_finite I J

end Parisi.Profile.Proofs
