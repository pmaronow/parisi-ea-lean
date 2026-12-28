module
public import Parisi.ExchangeScore.Statements.Endpoint
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory ProbabilityTheory

private lemma xsIid_toMeasure_eq (I : Type) :
    (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl

private lemma xsIid_precomp_eq_piCongrLeft {I : Type} (π : Equiv.Perm I) :
    (fun z : I → ℝ => z ∘ π) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm) := by
  funext z b
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) π.symm z (π b)
  simpa using h.symm

public theorem XsIid : Parisi.XsIidStatement := by
  intro I π
  have hmap : (Measure.infinitePi fun _ : I => gaussianReal 0 1).map
      (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm) =
        Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
    Measure.infinitePi_map_piCongrLeft (fun _ : I => gaussianReal 0 1) π.symm
  rw [xsIid_precomp_eq_piCongrLeft π, xsIid_toMeasure_eq I]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm).measurable, hmap⟩

end Parisi.ExchangeScore.Proofs
