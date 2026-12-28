module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

private theorem comp_eq_piCongrLeft (I : Type) (π : Equiv.Perm I) :
    (fun z : I → ℝ => z ∘ π) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm) := by
  funext z i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) π.symm z (π i)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem piCongrLeft_measurePreserving (I : Type) (π : Equiv.Perm I) :
    MeasurePreserving (⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm))
      (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1)
      (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1) :=
  ⟨(MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) π.symm).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : I => ProbabilityTheory.gaussianReal 0 1) π.symm⟩

public theorem AKIidPerm : Parisi.AKIidPermStatement := by
  unfold Parisi.AKIidPermStatement
  intro I π
  rw [comp_eq_piCongrLeft I π]
  exact piCongrLeft_measurePreserving I π

end Parisi.AuxKernel.Proofs
