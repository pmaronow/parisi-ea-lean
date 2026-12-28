-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.BakryEmery.Bochner.Basic
public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.BakryEmery.IntegrationByParts.Basic

@[expose] public section

section

open MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace FunctionalInequalities.Analysis.BakryEmery

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in

theorem convexOn_of_hessian_ge {U : E → ℝ} (hU : ContDiff ℝ 2 U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hH : ∀ x v, ρ * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ U x v v) :
    ConvexOn ℝ Set.univ U := by
  have hline :
      ∀ (x v : E), ConvexOn ℝ Set.univ (fun t : ℝ => U (x + t • v)) := by
    intro x v
    let g : ℝ → ℝ := fun t => U (x + t • v)
    have hg : ContDiff ℝ 2 g := by
      dsimp [g]
      exact hU.comp (by fun_prop)
    have hg' : ContDiff ℝ (1 + 1) g := by
      norm_num
      exact hg
    have hgd : ContDiff ℝ 1 (deriv g) := by
      exact (contDiff_succ_iff_deriv.mp hg').2.2
    refine convexOn_of_deriv2_nonneg' convex_univ
      ((hg.differentiable (by norm_num)).differentiableOn)
      ((hgd.differentiable (by norm_num)).differentiableOn) ?_
    intro t ht
    have hshift :
        deriv (deriv (fun s : ℝ => g (s + t))) 0 =
          deriv (deriv g) t := by
      have h₁ :
          deriv (fun s : ℝ => g (s + t)) =
            (fun s => deriv g (s + t)) := by
        funext s
        rw [deriv_comp_add_const]
      rw [h₁, deriv_comp_add_const]
      simp
    have hline₂ :
        (fun s : ℝ => g (s + t)) =
          (fun s : ℝ => U ((x + t • v) + s • v)) := by
      funext s
      dsimp [g]
      congr 1
      module
    have hsecond :
        deriv (deriv g) t =
          bilinearIteratedFDerivTwo ℝ U (x + t • v) v v := by
      rw [← hshift, hline₂]
      exact deriv_deriv_line hU (x + t • v) v
    have hnonneg : 0 ≤ deriv (deriv g) t := by
      rw [hsecond]
      exact
        le_trans
          (mul_nonneg hρ (sq_nonneg ‖v‖))
          (hH (x + t • v) v)
    simpa [Function.iterate_succ_apply, Function.iterate_zero_apply, g] using hnonneg
  refine ⟨convex_univ, ?_⟩
  intro a ha b hb α β hα hβ hαβ
  have h := hline a (b - a)
  have h' :=
    h.2 (show (0 : ℝ) ∈ Set.univ by simp)
      (show (1 : ℝ) ∈ Set.univ by simp) hα hβ hαβ
  have hα' : α = 1 - β := by
    linarith
  have hab : α • a + β • b = a + β • (b - a) := by
    rw [hα']
    module
  rw [hab]
  simpa [hα', smul_eq_mul] using h'

theorem mul_gamma_le_gammaTwo {U f : E → ℝ} (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 3 f) {ρ : ℝ}
    (hH : ∀ x v, ρ * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ U x v v) (x : E) :
    ρ * gamma f f x ≤ gammaTwo U f x := by
  rw [gammaTwo_eq_hessianSqStdBasis_add hU hf x, gamma_self]
  have hH' := hH x (gradient f x)
  have hnonneg := hessianSqStdBasis_nonneg f x
  linarith

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

section CurvatureIntegrability

omit [m.IsAddHaarMeasure]

theorem integrable_weightedLaplacian_gamma {U f : E → ℝ} (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) :
    MeasureTheory.Integrable (fun x => weightedLaplacian U (fun y => gamma f f y) x)
      (m.tilted (-U)) := by
  have hgamma : ContDiff ℝ 2 (gamma f f) := by
    exact contDiff_gamma (n := 2) hf hf (by norm_num) (by norm_num)
  have hcont :
      Continuous (fun x => weightedLaplacian U (fun y => gamma f f y) x) := by
    simpa using
      (continuous_weightedLaplacian (U := U) (f := gamma f f)
        (hU.of_le (by norm_num)) hgamma)
  have hcompact :
      HasCompactSupport
        (fun x => weightedLaplacian U (fun y => gamma f f y) x) := by
    simpa using
      (hasCompactSupport_weightedLaplacian U
        (hasCompactSupport_gamma_left f hfc))
  exact hcont.integrable_of_hasCompactSupport hcompact

theorem integrable_gamma_weightedLaplacian {U f : E → ℝ} (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) :
    MeasureTheory.Integrable (fun x => gamma f (weightedLaplacian U f) x) (m.tilted (-U)) := by
  have hL : ContDiff ℝ 1 (weightedLaplacian U f) := by
    exact contDiff_weightedLaplacian (n := 1) hU hf
      (by norm_num) (by norm_num)
  have hgamma : ContDiff ℝ 0 (gamma f (weightedLaplacian U f)) := by
    exact contDiff_gamma (n := 0) hf hL
      (by norm_num) (by norm_num)
  have hcont :
      Continuous (fun x => gamma f (weightedLaplacian U f) x) := by
    simpa using hgamma.continuous
  have hcompact :
      HasCompactSupport (fun x => gamma f (weightedLaplacian U f) x) := by
    simpa using
      (hasCompactSupport_gamma_left (weightedLaplacian U f) hfc)
  exact hcont.integrable_of_hasCompactSupport hcompact

end CurvatureIntegrability

theorem integral_weightedLaplacian_gamma_eq_zero {U f : E → ℝ} (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) :
    ∫ x, weightedLaplacian U (fun y => gamma f f y) x ∂(m.tilted (-U)) = 0 := by
  have h :=
    integral_inner_gradient_tilted m
      (U := U) (f := fun y => gamma f f y) (g := fun _ : E => (1 : ℝ))
      (hU.of_le (by norm_num))
      (contDiff_gamma (n := 2) hf hf (by norm_num) (by norm_num))
      (hasCompactSupport_gamma_left f hfc)
      (contDiff_const (c := (1 : ℝ)))
  simp only [gradient_fun_const, inner_zero_right, integral_zero, mul_one, integral_neg] at h
  exact neg_eq_zero.mp h.symm

theorem integral_gamma_weightedLaplacian_eq {U f : E → ℝ} (hU : ContDiff ℝ 2 U)
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) :
    ∫ x, gamma f (weightedLaplacian U f) x ∂(m.tilted (-U)) =
      -∫ x, weightedLaplacian U f x ^ 2 ∂(m.tilted (-U)) := by
  have hL : ContDiff ℝ 1 (weightedLaplacian U f) := by
    exact contDiff_weightedLaplacian (n := 1) hU hf
      (by norm_num) (by norm_num)
  have h :=
    integral_inner_gradient_tilted m
      (U := U) (f := f) (g := weightedLaplacian U f)
      (hU.of_le (by norm_num))
      (hf.of_le (by norm_num))
      hfc hL
  calc
    ∫ x, gamma f (weightedLaplacian U f) x ∂(m.tilted (-U)) =
        ∫ x, ⟪gradient f x, gradient (weightedLaplacian U f) x⟫
          ∂(m.tilted (-U)) := by
            simp only [gamma_apply]
    _ = ∫ x, -weightedLaplacian U f x * weightedLaplacian U f x
          ∂(m.tilted (-U)) := h
    _ = ∫ x, -(weightedLaplacian U f x ^ 2) ∂(m.tilted (-U)) := by
          congr 1
          funext x
          ring
    _ = -∫ x, weightedLaplacian U f x ^ 2 ∂(m.tilted (-U)) := by
          rw [integral_neg]

theorem integral_gammaTwo_eq {U f : E → ℝ} (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) :
    ∫ x, gammaTwo U f x ∂(m.tilted (-U)) = ∫ x, weightedLaplacian U f x ^ 2 ∂(m.tilted (-U)) := by
  simp only [gammaTwo_apply]
  rw [integral_sub
    ((integrable_weightedLaplacian_gamma m hU hf hfc).div_const 2)
    (integrable_gamma_weightedLaplacian m hU hf hfc),
    integral_div,
    integral_weightedLaplacian_gamma_eq_zero m hU hf hfc,
    integral_gamma_weightedLaplacian_eq m hU hf hfc]
  ring

theorem mul_integral_gamma_le {U f : E → ℝ} (hU : ContDiff ℝ 2 U) (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {ρ : ℝ}
    (hH : ∀ x v, ρ * ‖v‖ ^ 2 ≤ bilinearIteratedFDerivTwo ℝ U x v v) :
    ρ * ∫ x, gamma f f x ∂(m.tilted (-U)) ≤ ∫ x, weightedLaplacian U f x ^ 2 ∂(m.tilted (-U)) := by
  let μ := m.tilted (-U)

  have hgamma : ContDiff ℝ 2 (gamma f f) := by
    exact contDiff_gamma (n := 2) hf hf (by norm_num) (by norm_num)

  have hgamma_cont : Continuous (fun x => gamma f f x) := by
    simpa using hgamma.continuous

  have hgamma_compact : HasCompactSupport (fun x => gamma f f x) := by
    simpa using hasCompactSupport_gamma_left f hfc

  have hgamma_integrable : Integrable (fun x => gamma f f x) μ := by
    dsimp [μ]
    exact hgamma_cont.integrable_of_hasCompactSupport hgamma_compact

  have hscaled_integrable : Integrable (fun x => ρ * gamma f f x) μ := by
    exact hgamma_integrable.const_mul ρ

  have hgammaTwo_integrable : Integrable (fun x => gammaTwo U f x) μ := by
    have h₁ :
        Integrable
          ((fun x => weightedLaplacian U (fun y => gamma f f y) x / 2) -
            (fun x => gamma f (weightedLaplacian U f) x)) μ := by
      exact
        ((integrable_weightedLaplacian_gamma m hU hf hfc).div_const 2).sub
          (integrable_gamma_weightedLaplacian m hU hf hfc)
    convert h₁ using 1
    funext x
    rfl

  have hpoint :
      ∀ x, ρ * gamma f f x ≤ gammaTwo U f x := by
    intro x
    exact mul_gamma_le_gammaTwo hU hf hH x

  rw [← integral_const_mul]
  rw [← integral_gammaTwo_eq m hU hf hfc]
  exact integral_mono hscaled_integrable hgammaTwo_integrable hpoint

end FunctionalInequalities.Analysis.BakryEmery

namespace FunctionalInequalities.Analysis.BakryEmery

section CompactCoercivity

open scoped BigOperators Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
private theorem integrable_hessianSqStdBasis
    (m : Measure E) [m.IsAddHaarMeasure]
    {U u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    Integrable (fun x => hessianSqStdBasis u x) (m.tilted (-U)) := by
  classical
  let μ : Measure E := m.tilted (-U)
  have hentry_cont (i j : Fin (Module.finrank ℝ E)) :
      Continuous (fun x =>
        bilinearIteratedFDerivTwo ℝ u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) := by
    exact (contDiff_bilinearIteratedFDerivTwo_apply hu
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)).continuous
  have hentry_support (i j : Fin (Module.finrank ℝ E)) :
      HasCompactSupport (fun x =>
        bilinearIteratedFDerivTwo ℝ u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) := by
    have heq :
        (fun x =>
          bilinearIteratedFDerivTwo ℝ u x
            (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) =
          (fun x =>
            iteratedFDeriv ℝ 2 u x
              ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) := by
      funext x
      simpa using
        (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j))
    rw [heq]
    simpa only [Function.comp_def] using
      ((huc.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
        (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ =>
          L ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) (by
            change
              (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
                  ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j] = 0
            simp))
  have hentry_integrable (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x =>
        (bilinearIteratedFDerivTwo ℝ u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) ^ 2) μ := by
    have hsq : HasCompactSupport (fun x =>
        (bilinearIteratedFDerivTwo ℝ u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) ^ 2) := by
      exact (hentry_support i j).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact ((hentry_cont i j).pow 2).integrable_of_hasCompactSupport hsq
  have hsum : Integrable (fun x =>
      ∑ i, ∑ j,
        (bilinearIteratedFDerivTwo ℝ u x
          (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) ^ 2) μ := by
    refine integrable_finsetSum _ ?_
    intro i hi
    refine integrable_finsetSum _ ?_
    intro j hj
    exact hentry_integrable i j
  simpa [μ, hessianSqStdBasis_apply] using hsum

theorem compact_ordinary_diffusion_coercivity (m : Measure E) [m.IsAddHaarMeasure] {U u : E → ℝ}
    (hU : ContDiff ℝ 2 U) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    Integrable (fun x => bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x))
        (m.tilted (-U)) ∧
      Integrable (fun x => weightedLaplacian U u x ^ 2) (m.tilted (-U)) ∧
        ∫ x, bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x) ∂(m.tilted (-U)) ≤
          ∫ x, weightedLaplacian U u x ^ 2 ∂(m.tilted (-U)) := by
  classical
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu3 : ContDiff ℝ 3 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  let μ : Measure E := m.tilted (-U)
  have hL_integrable : Integrable (fun x => weightedLaplacian U u x ^ 2) μ := by
    have hL_support : HasCompactSupport (weightedLaplacian U u) :=
      hasCompactSupport_weightedLaplacian U huc
    have hL_sq_support : HasCompactSupport (fun x => weightedLaplacian U u x ^ 2) := by
      exact hL_support.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact
      ((continuous_weightedLaplacian hU1 hu2).pow 2).integrable_of_hasCompactSupport
        hL_sq_support
  have hgamma_integrable : Integrable (fun x => gammaTwo U u x) μ := by
    have h₁ :
      Integrable
        ((fun x => weightedLaplacian U (fun y => gamma u u y) x / 2) -
          (fun x => gamma u (weightedLaplacian U u) x))
        μ := by
      exact
        ((integrable_weightedLaplacian_gamma m hU hu3 huc).div_const 2).sub
          (integrable_gamma_weightedLaplacian m hU hu3 huc)
    convert h₁ using 1
    funext x
    rfl
  have hhessianSq_integrable : Integrable (fun x => hessianSqStdBasis u x) μ := by
    exact integrable_hessianSqStdBasis (U := U) m hu huc
  have henergy_integrable :
    Integrable (fun x => bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x)) μ := by
    have hsub := hgamma_integrable.sub hhessianSq_integrable
    convert hsub using 1
    funext x
    change
      bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x) =
        gammaTwo U u x - hessianSqStdBasis u x
    rw [gammaTwo_eq_hessianSqStdBasis_add hU hu3 x]
    ring
  have hpoint :
    ∀ x, bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x) ≤ gammaTwo U u x := by
    intro x
    rw [gammaTwo_eq_hessianSqStdBasis_add hU hu3 x]
    linarith [hessianSqStdBasis_nonneg u x]
  refine ⟨?_, ?_, ?_⟩
  · simpa [μ] using henergy_integrable
  · simpa [μ] using hL_integrable
  · calc
      ∫ x, bilinearIteratedFDerivTwo ℝ U x (gradient u x) (gradient u x) ∂μ ≤
          ∫ x, gammaTwo U u x ∂μ :=
        integral_mono henergy_integrable hgamma_integrable hpoint
      _ = ∫ x, weightedLaplacian U u x ^ 2 ∂μ := integral_gammaTwo_eq m hU hu3 huc

end CompactCoercivity

end FunctionalInequalities.Analysis.BakryEmery
