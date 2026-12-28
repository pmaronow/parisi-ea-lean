module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory ProbabilityTheory

private lemma riEll_continuous : Continuous Parisi.riEll := by
  unfold Parisi.riEll
  exact (Real.continuous_cosh.const_mul 2).log
    (fun h => (mul_pos two_pos (Real.cosh_pos h)).ne')

private lemma log_two_nonneg' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)

private lemma riEll_integrable (p : Parisi.Parameters)
    (hsq : Integrable (fun h : ℝ => h ^ 2) (gaussianReal 0 p.γ.toNNReal))
    (hb : ∀ h : ℝ, Real.log 2 ≤ Parisi.riEll h ∧ Parisi.riEll h ≤ Real.log 2 + h ^ 2 / 2) :
    Integrable Parisi.riEll (gaussianReal 0 p.γ.toNNReal) := by
  have hc : Integrable (fun _ : ℝ => Real.log 2) (gaussianReal 0 p.γ.toNNReal) :=
    integrable_const _
  have hg : Integrable (fun h : ℝ => Real.log 2 + h ^ 2 / 2) (gaussianReal 0 p.γ.toNNReal) :=
    hc.add (hsq.div_const 2)
  refine Integrable.mono' hg riEll_continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun h => ?_)
  rw [Real.norm_of_nonneg (le_trans log_two_nonneg' (hb h).1)]
  exact (hb h).2

public theorem riBaseStep : Parisi.riBaseStepStatement := by
  unfold Parisi.riBaseStepStatement Parisi.riBaseStatement
  intro hs hb p
  unfold Parisi.riGaussianSquareStatement at hs
  unfold Parisi.riEllBoundsStatement at hb
  obtain ⟨hsq, hv⟩ := hs p
  have hv' : ∫ h : ℝ, h ^ 2 ∂gaussianReal 0 p.γ.toNNReal = p.γ := hv
  have hint : Integrable Parisi.riEll (gaussianReal 0 p.γ.toNNReal) :=
    riEll_integrable p hsq hb
  have hc : Integrable (fun _ : ℝ => Real.log 2) (gaussianReal 0 p.γ.toNNReal) :=
    integrable_const _
  have hg : Integrable (fun h : ℝ => Real.log 2 + h ^ 2 / 2) (gaussianReal 0 p.γ.toNNReal) :=
    hc.add (hsq.div_const 2)
  refine ⟨hint, ?_, ?_, ?_⟩
  · show 0 ≤ ∫ h, Parisi.riEll h ∂gaussianReal 0 p.γ.toNNReal
    exact integral_nonneg fun h => le_trans log_two_nonneg' (hb h).1
  · show Real.log 2 ≤ ∫ h, Parisi.riEll h ∂gaussianReal 0 p.γ.toNNReal
    have h1 : ∫ _h : ℝ, Real.log 2 ∂gaussianReal 0 p.γ.toNNReal = Real.log 2 := by
      simp
    calc Real.log 2 = ∫ _h : ℝ, Real.log 2 ∂gaussianReal 0 p.γ.toNNReal := h1.symm
      _ ≤ ∫ h, Parisi.riEll h ∂gaussianReal 0 p.γ.toNNReal :=
        integral_mono hc hint fun h => (hb h).1
  · show ∫ h, Parisi.riEll h ∂gaussianReal 0 p.γ.toNNReal ≤ Real.log 2 + p.γ / 2
    have h2 : ∫ h : ℝ, (Real.log 2 + h ^ 2 / 2) ∂gaussianReal 0 p.γ.toNNReal
        = Real.log 2 + p.γ / 2 := by
      rw [integral_add hc (hsq.div_const 2), integral_const, integral_div, hv']
      simp
    calc ∫ h, Parisi.riEll h ∂gaussianReal 0 p.γ.toNNReal
        ≤ ∫ h : ℝ, (Real.log 2 + h ^ 2 / 2) ∂gaussianReal 0 p.γ.toNNReal :=
          integral_mono hint hg fun h => (hb h).2
      _ = Real.log 2 + p.γ / 2 := h2

end Parisi.RetentionIdentity.Proofs
