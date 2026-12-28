module
public import Parisi.Concentration.Statements.Smoothing
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

namespace Parisi.Concentration.Proofs

open MeasureTheory Metric Set
open scoped ContDiff Convolution

private theorem bump_concKernel {n : ℕ} (φ : ContDiffBump (0 : Fin n → ℝ)) :
    Parisi.concKernel (φ.normed volume) := by
  unfold Parisi.concKernel
  exact ⟨φ.continuous_normed, φ.hasCompactSupport_normed, φ.nonneg_normed,
    φ.integrable_normed, φ.integral_normed⟩

private theorem bump_contDiff_average {n : ℕ} (φ : ContDiffBump (0 : Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (hu : Continuous u) :
    ContDiff ℝ ∞ (Parisi.concAverage (φ.normed volume) u) := by
  have hconv : Parisi.concAverage (φ.normed volume) u =
      (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
    funext x
    simp only [Parisi.concAverage, convolution_lsmul, smul_eq_mul]
  rw [hconv]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hu.locallyIntegrable

private theorem bump_error {n : ℕ} (φ : ContDiffBump (0 : Fin n → ℝ)) (δ ε : ℝ)
    (hφ : φ.rOut ≤ δ) (u : (Fin n → ℝ) → ℝ) (hu : Continuous u)
    (hδu : ∀ a b : Fin n → ℝ, dist a b < δ → dist (u a) (u b) < ε)
    (x : Fin n → ℝ) :
    |Parisi.concAverage (φ.normed volume) u x - u x| ≤ ε := by
  have hρ0 : ∀ y, 0 ≤ (φ.normed volume) y := φ.nonneg_normed
  have hρint : Integrable (φ.normed volume) volume := φ.integrable_normed
  have hρ1 : ∫ y, (φ.normed volume) y = 1 := φ.integral_normed
  have hρs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρc : Continuous (φ.normed volume) := φ.continuous_normed
  have hsupp : ∀ y, (φ.normed volume) y ≠ 0 → dist y 0 < δ := by
    intro y hy
    have hmem : y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq, mem_ball] at hmem
    linarith
  have hint1 : Integrable (fun y => (φ.normed volume) y * u (x - y)) volume := by
    have hc : Continuous (fun y => (φ.normed volume) y * u (x - y)) :=
      hρc.mul (hu.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun y => (φ.normed volume) y * u (x - y)) :=
      hρs.mul_right (f' := fun y => u (x - y))
    exact hc.integrable_of_hasCompactSupport hcs
  have hI0 : Integrable (fun y => (φ.normed volume) y * u x) volume :=
    hρint.mul_const (u x)
  have hval : ∫ y, (φ.normed volume) y * u x = u x := by
    rw [integral_mul_const, hρ1, one_mul]
  have hdiff : Parisi.concAverage (φ.normed volume) u x - u x =
      ∫ y, (φ.normed volume) y * (u (x - y) - u x) := by
    have e1 : Parisi.concAverage (φ.normed volume) u x =
        ∫ y, (φ.normed volume) y * u (x - y) := rfl
    rw [e1]
    conv_lhs => rw [← hval]
    rw [← integral_sub hint1 hI0]
    congr 1
    ext y
    ring
  have hbd : ‖∫ y, (φ.normed volume) y * (u (x - y) - u x)‖ ≤
      ∫ y, ε * (φ.normed volume) y := by
    apply norm_integral_le_of_norm_le
    · exact hρint.const_mul ε
    · refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : (φ.normed volume) y = 0
      · simp [hy]
      · have hd : dist y 0 < δ := hsupp y hy
        have h1 : dist (x - y) x = dist y 0 := by
          simp [dist_eq_norm]
        have hb : dist (u (x - y)) (u x) < ε := hδu (x - y) x (by rw [h1]; exact hd)
        have hb' : |u (x - y) - u x| ≤ ε := by
          rw [← Real.dist_eq]
          exact hb.le
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm ε]
        exact mul_le_mul_of_nonneg_left hb' (hρ0 y)
  have hfinal : ∫ y, ε * (φ.normed volume) y = ε := by
    rw [integral_const_mul, hρ1, mul_one]
  rw [hdiff, ← Real.norm_eq_abs]
  exact hbd.trans (le_of_eq hfinal)

public theorem ConcKernel : Parisi.ConcKernelStatement := by
  intro n u hu ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : Fin n → ℝ), φ.rOut ≤ δ :=
    ⟨⟨δ / 4, δ / 2, by linarith, by linarith⟩, by show δ / 2 ≤ δ; linarith⟩
  refine ⟨φ.normed volume, bump_concKernel φ, bump_contDiff_average φ u hu.continuous, ?_⟩
  intro x
  exact bump_error φ δ ε hφ u hu.continuous (fun a b h => hδu h) x

end Parisi.Concentration.Proofs
