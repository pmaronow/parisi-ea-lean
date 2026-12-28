module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory

private lemma integrable_id_std : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)

private lemma mean_affine_std (x s c : ℝ) :
    ∫ z, (x + Real.sqrt s * z + c) ∂(gaussianReal 0 1) = x + c := by
  have h3 : Integrable (fun z : ℝ => Real.sqrt s * z) (gaussianReal 0 1) :=
    integrable_id_std.const_mul _
  have h1 : Integrable (fun z : ℝ => x + Real.sqrt s * z) (gaussianReal 0 1) :=
    (integrable_const x).add h3
  have h2 : Integrable (fun _ : ℝ => c) (gaussianReal 0 1) := integrable_const c
  rw [integral_add h1 h2, integral_add (integrable_const x) h3, integral_const,
    integral_const_mul, integral_id_gaussianReal]
  simp

private lemma mgf_std (t : ℝ) :
    ∫ z, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  unfold ProbabilityTheory.mgf at h
  simpa using h

private lemma exp_affine_std (θ s x c : ℝ) (hs : 0 ≤ s) :
    ∫ z, Real.exp (θ * (x + Real.sqrt s * z + c)) ∂(gaussianReal 0 1)
      = Real.exp (θ * (x + c) + θ ^ 2 * s / 2) := by
  have hfac : ∀ z : ℝ, Real.exp (θ * (x + Real.sqrt s * z + c))
      = Real.exp (θ * (x + c)) * Real.exp ((θ * Real.sqrt s) * z) := by
    intro z
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hfac]
  rw [integral_const_mul, mgf_std, ← Real.exp_add]
  congr 1
  rw [mul_pow, Real.sq_sqrt hs]

public theorem GFAffineStep : Parisi.GFAffineStepStatement := by
  intro θ s c x hs
  simp only [Parisi.smooth]
  by_cases hθ : θ = 0
  · simp only [hθ, ↓reduceIte, zero_mul, zero_div, add_zero]
    have h := mean_affine_std x s c
    unfold Parisi.standard
    rw [h]
  · simp only [hθ, ↓reduceIte]
    unfold Parisi.standard
    rw [exp_affine_std θ s x c hs, Real.log_exp]
    field_simp
    ring

end Parisi.GuerraFinite.Proofs
