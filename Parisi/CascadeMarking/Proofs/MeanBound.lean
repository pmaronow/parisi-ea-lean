module
public import Parisi.CascadeMarking.Statements.Prefix

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory OAI.IsingPerceptron

private lemma expMoment_of_le_add {T : Type} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {g : T → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hexp : Integrable (fun a => Real.exp (g a)) μ)
    {F : T → ℝ} (hF : Measurable F) (c : ℝ) (hFc : ∀ a, F a ≤ c + g a) :
    Integrable (fun a => Real.exp (b * F a)) μ := by
  refine Integrable.mono' (hexp.const_mul (Real.exp (b * c))) ?_ ?_
  · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hF)).aestronglyMeasurable
  · refine ae_of_all _ (fun a => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : b * F a ≤ b * (c + g a) := mul_le_mul_of_nonneg_left (hFc a) hb0.le
    have h2 : b * g a ≤ g a := by nlinarith [hg0 a]
    nlinarith

public theorem MeanBound : Parisi.CascadeMarking.MeanBoundStatement := by
  intro T _ ν b hb g hgm hg0 hexp
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  refine ⟨max (-logMean b ν.toMeasure (fun a => -g a)) (logMean b ν.toMeasure g), ?_⟩
  intro K F hF hFb
  have hup : ∀ a, F a ≤ K + g a := fun a => (abs_le.mp (hFb a)).2
  have hlo : ∀ a, -K + -g a ≤ F a := fun a => by linarith [(abs_le.mp (hFb a)).1]
  have hFint : Integrable (fun a => Real.exp (b * F a)) ν.toMeasure :=
    expMoment_of_le_add ν.toMeasure hb0 hb1 hg0 hexp hF K hup
  have hgI : Integrable (fun a => Real.exp (b * g a)) ν.toMeasure :=
    expMoment_of_le_add ν.toMeasure hb0 hb1 hg0 hexp hgm 0 (fun a => by linarith [hg0 a])
  have hnI : Integrable (fun a => Real.exp (b * -g a)) ν.toMeasure :=
    expMoment_of_le_add ν.toMeasure hb0 hb1 hg0 hexp hgm.neg 0 (fun a => by linarith [hg0 a])
  have hGI : Integrable (fun a => Real.exp (b * (K + g a))) ν.toMeasure :=
    expMoment_of_le_add ν.toMeasure hb0 hb1 hg0 hexp (measurable_const.add hgm) K
      (fun a => le_refl _)
  have hLI : Integrable (fun a => Real.exp (b * (-K + -g a))) ν.toMeasure :=
    expMoment_of_le_add ν.toMeasure hb0 hb1 hg0 hexp (measurable_const.add hgm.neg) (-K)
      (fun a => by linarith [hg0 a])
  have hmono1 : logMean b ν.toMeasure F ≤ logMean b ν.toMeasure (fun a => K + g a) :=
    logMean_mono ν.toMeasure hb0 hFint hGI hup
  have hmono2 : logMean b ν.toMeasure (fun a => -K + -g a) ≤ logMean b ν.toMeasure F :=
    logMean_mono ν.toMeasure hb0 hLI hFint hlo
  have hE1 : logMean b ν.toMeasure (fun a => K + g a) = K + logMean b ν.toMeasure g :=
    logMean_const_add ν.toMeasure hb0.ne' hgI K
  have hE2 : logMean b ν.toMeasure (fun a => -K + -g a)
      = -K + logMean b ν.toMeasure (fun a => -g a) :=
    logMean_const_add ν.toMeasure hb0.ne' hnI (-K)
  have hgC : logMean b ν.toMeasure g
      ≤ max (-logMean b ν.toMeasure (fun a => -g a)) (logMean b ν.toMeasure g) :=
    le_max_right _ _
  have hnC : -logMean b ν.toMeasure (fun a => -g a)
      ≤ max (-logMean b ν.toMeasure (fun a => -g a)) (logMean b ν.toMeasure g) :=
    le_max_left _ _
  refine ⟨hFint, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith
  · linarith

end Parisi.CascadeMarking.Proofs
