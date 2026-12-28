module
public import Parisi.Sensitivity.Statements.Site

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi.Sensitivity.Proofs
open Parisi Local

private theorem iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) :=
  Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

private theorem sensSplit_measurePreserving (V : Type) [Fintype V] [DecidableEq V] (i : V) :
    MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Features (Outside i) ⊕ Outside i => ℝ))
      (iid (Features (Outside i) ⊕ Outside i)).toMeasure
      ((iid (Features (Outside i))).toMeasure.prod (iid (Outside i)).toMeasure) := by
  rw [iid_toMeasure_eq_pi (Features (Outside i) ⊕ Outside i),
    iid_toMeasure_eq_pi (Features (Outside i)), iid_toMeasure_eq_pi (Outside i)]
  exact measurePreserving_sumPiEquivProdPi (fun _ : Features (Outside i) ⊕ Outside i => gaussianReal 0 1)

private theorem sensProject_measurePreserving (V : Type) [Fintype V] [DecidableEq V] (i : V)
    (hres : SensRestrictStatement) (hcol : Function.Injective (sensColumns i)) :
    MeasurePreserving (sensProject i) (sensNoise V)
      ((sensNoise (Outside i)).prod (iid (Outside i)).toMeasure) := by
  have R := hres (Features (Outside i) ⊕ Outside i) (Features V) (sensColumns i) hcol
  have S := sensSplit_measurePreserving V i
  have key : sensProject i =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Features (Outside i) ⊕ Outside i => ℝ)) ∘
        (fun z : Features V → ℝ => fun j : Features (Outside i) ⊕ Outside i => z (sensColumns i j)) :=
    rfl
  rw [key]
  exact S.comp R

public theorem SensProjectionStep : Parisi.SensProjectionStepStatement := by
  intro hcols hres V _ _ i
  exact sensProject_measurePreserving V i hres (hcols V i).1

end Parisi.Sensitivity.Proofs
