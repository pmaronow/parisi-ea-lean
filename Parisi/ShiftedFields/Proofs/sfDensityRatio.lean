module
public import Parisi.ShiftedFields.Statements.Scalar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
namespace Parisi.ShiftedFields.Proofs

private lemma toNNReal_ne_zero_of_pos {s : ℝ} (hs : 0 < s) : s.toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr hs).ne'

private lemma sfNormal_ac_volume {s : ℝ} (hs : 0 < s) :
    Parisi.sfNormal s ≪ volume :=
  gaussianReal_absolutelyContinuous 0 (toNNReal_ne_zero_of_pos hs)

private lemma volume_ac_sfNormal {s : ℝ} (hs : 0 < s) :
    volume ≪ Parisi.sfNormal s :=
  gaussianReal_absolutelyContinuous' 0 (toNNReal_ne_zero_of_pos hs)

private lemma sfNormal_ac_sfNormal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Parisi.sfNormal s ≪ Parisi.sfNormal t :=
  (sfNormal_ac_volume hs).trans (volume_ac_sfNormal ht)

public theorem sfDensityRatio : Parisi.sfDensityRatioStatement := by
  unfold Parisi.sfDensityRatioStatement
  intro s t hs ht
  refine ⟨sfNormal_ac_sfNormal hs ht, ?_⟩

  have hdiv : (Parisi.sfNormal s).rnDeriv (Parisi.sfNormal t) =ᵐ[Parisi.sfNormal t]
      fun x => (Parisi.sfNormal s).rnDeriv volume x / (Parisi.sfNormal t).rnDeriv volume x :=
    Measure.rnDeriv_eq_div (sfNormal_ac_volume hs) (sfNormal_ac_volume ht)

  have hdiv' : (Parisi.sfNormal s).rnDeriv (Parisi.sfNormal t) =ᵐ[Parisi.sfNormal s]
      fun x => (Parisi.sfNormal s).rnDeriv volume x / (Parisi.sfNormal t).rnDeriv volume x :=
    (sfNormal_ac_sfNormal hs ht).ae_eq hdiv

  have hP : (Parisi.sfNormal s).rnDeriv volume =ᵐ[Parisi.sfNormal s]
      gaussianPDF 0 s.toNNReal :=
    (sfNormal_ac_volume hs).ae_eq (rnDeriv_gaussianReal 0 s.toNNReal)
  have hQ : (Parisi.sfNormal t).rnDeriv volume =ᵐ[Parisi.sfNormal s]
      gaussianPDF 0 t.toNNReal :=
    (sfNormal_ac_volume hs).ae_eq (rnDeriv_gaussianReal 0 t.toNNReal)
  filter_upwards [hdiv', hP, hQ] with x h1 h2 h3
  show Real.log ((Parisi.sfNormal s).rnDeriv (Parisi.sfNormal t) x).toReal = _
  rw [h1, h2, h3, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF]

end Parisi.ShiftedFields.Proofs
