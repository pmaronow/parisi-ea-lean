module
public import Parisi.Permutations.Statements.Relabel
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace Parisi.Permutations.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl

private lemma piCongrLeft_eq_precomp {I : Type} (τ : Equiv.Perm I) (z : I → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) τ.symm z = z ∘ τ := by
  funext b
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) τ.symm z (τ b)
  simpa using h

public theorem PermNoise : Parisi.PermNoiseStatement := by
  intro I τ
  have hmap : (Measure.infinitePi fun _ : I => gaussianReal 0 1).map
      (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) τ.symm) =
        Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
    Measure.infinitePi_map_piCongrLeft (fun _ : I => gaussianReal 0 1) τ.symm
  have hfun : (fun z : I → ℝ => z ∘ τ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) τ.symm) :=
    funext fun z => (piCongrLeft_eq_precomp τ z).symm
  rw [hfun, iid_toMeasure_eq]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) τ.symm).measurable, hmap⟩

end Parisi.Permutations.Proofs
