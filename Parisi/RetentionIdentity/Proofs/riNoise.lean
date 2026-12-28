module
public import Parisi.RetentionIdentity.Statements.Transport

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Parisi.RetentionIdentity.Proofs

private lemma comp_measurable_riNoise {I J : Type} (d : I ≃ J) :
    Measurable (fun z : J → ℝ => z ∘ d) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (d i))

private lemma comp_eq_piCongrLeft_riNoise {I J : Type} (d : I ≃ J) :
    (fun z : J → ℝ => z ∘ d) =
      (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) d.symm : (J → ℝ) → (I → ℝ)) := by
  funext z
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

public theorem riNoise : Parisi.riNoiseStatement := by
  unfold Parisi.riNoiseStatement
  intro I J _ _ d
  refine ⟨comp_measurable_riNoise d, ?_⟩
  have hL := Measure.infinitePi_map_piCongrLeft (fun _ : I => gaussianReal 0 1) d.symm
  change Measure.map (fun z : J → ℝ => z ∘ d)
      (Measure.infinitePi fun _ : J => gaussianReal 0 1) =
    Measure.infinitePi fun _ : I => gaussianReal 0 1
  rw [comp_eq_piCongrLeft_riNoise d]
  exact hL

end Parisi.RetentionIdentity.Proofs
