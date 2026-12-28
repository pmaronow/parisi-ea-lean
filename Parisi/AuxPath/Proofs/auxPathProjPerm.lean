module
public import Parisi.AuxPath.Statements.Project
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_infinitePi (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl

private lemma piCongrLeft_eq_precomp {I : Type} (π : Equiv.Perm I) (z : I → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm z = z ∘ π := by
  funext b
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) π.symm z (π b)
  simpa using h

public theorem auxPathProjPerm : Parisi.auxPathProjPermStatement := by
  intro I _ π
  have hmap : (Measure.infinitePi fun _ : I => gaussianReal 0 1).map
      (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm) =
        Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
    Measure.infinitePi_map_piCongrLeft (fun _ : I => gaussianReal 0 1) π.symm
  have hfun : (fun z : I → ℝ => z ∘ π) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm) :=
    funext fun z => (piCongrLeft_eq_precomp π z).symm
  unfold Parisi.auxPathProjPreserves
  rw [hfun, iid_toMeasure_eq_infinitePi]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm).measurableEmbedding,
    ⟨(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm).measurable, hmap⟩⟩

end Parisi.AuxPath.Proofs
