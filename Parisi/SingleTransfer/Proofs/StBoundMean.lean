module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.ST Parisi.Local

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem measurable_noisePart :
    Measurable (noisePart (d := d) (L := L)) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inl i)

private theorem noisePart_jointMap_eq (R : W d L → W d L) (U : Vec d L → Vec d L)
    (z : Inputs d L → ℝ) :
    noisePart (jointMap R U z) = R (noisePart z) :=
  rfl

private theorem integrable_lift (P : Law (Inputs d L → ℝ)) (u : W d L → ℝ)
    (hmeas : Measurable u) (B : ℝ) (hB : ∀ w, |u w| ≤ B) :
    Integrable (fun z : Inputs d L → ℝ => u (noisePart z)) P.toMeasure :=
  Integrable.of_mem_Icc (-B) B
    (hmeas.comp measurable_noisePart).aemeasurable
    (ae_of_all _ fun z => abs_le.mp (hB (noisePart z)))

private theorem gaugeJoint_lift (u : W d L → ℝ)
    (hgauge : ∀ τ w, u (gaugeNoise τ w) = u w) :
    GaugeJoint (fun (z : Inputs d L → ℝ) (_ : X d L) => u (noisePart z)) := by
  intro τ z σ
  show u (noisePart (jointMap (gaugeNoise τ) (signedVec τ) z)) = u (noisePart z)
  rw [noisePart_jointMap_eq]
  exact hgauge τ _

public theorem StBoundMean : Parisi.StBoundMeanStatement := by
  intro p d L hM s hs P hT u hu
  unfold NoisyBound at hu
  obtain ⟨hmeas, ⟨B, hB⟩, hgauge⟩ := hu
  have hint := integrable_lift P u hmeas B hB
  refine ⟨hint, ?_⟩
  have hGint : Integrable
      (plusEval (fun (z : Inputs d L → ℝ) (_ : X d L) => u (noisePart z))) P.toMeasure :=
    hint
  have hT' := (hT _ (gaugeJoint_lift u hgauge) hGint).2
  have hM' := hM s hs u hmeas ⟨B, hB⟩
  exact hT'.symm.trans hM'

end Parisi.SingleTransfer.Proofs
