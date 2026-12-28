-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.BakryEmery.Laplacian

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace FunctionalInequalities.Analysis.BakryEmery

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Gamma

variable [CompleteSpace E]

def gamma (f g : E → ℝ) (x : E) : ℝ := ⟪gradient f x, gradient g x⟫

theorem gamma_apply (f g : E → ℝ) (x : E) : gamma f g x = ⟪gradient f x, gradient g x⟫ := rfl

theorem gamma_comm (f g : E → ℝ) (x : E) : gamma f g x = gamma g f x := real_inner_comm _ _

theorem gamma_self (f : E → ℝ) (x : E) : gamma f f x = ‖gradient f x‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem gamma_self_fun (f : E → ℝ) : gamma f f = fun y => ‖gradient f y‖ ^ 2 :=
  funext (gamma_self f)

theorem contDiff_gamma {n p q : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ p f)
    (hg : ContDiff ℝ q g) (hp : n + 1 ≤ p) (hq : n + 1 ≤ q) : ContDiff ℝ n (gamma f g) :=
  ContDiff.inner ℝ (contDiff_gradient hf hp) (contDiff_gradient hg hq)

theorem hasCompactSupport_gamma_left {f : E → ℝ} (g : E → ℝ) (hfc : HasCompactSupport f) :
    HasCompactSupport (gamma f g) := by
  refine (hasCompactSupport_gradient hfc).mono fun x hx => ?_
  intro h0
  apply hx
  simp [gamma_apply, h0]

theorem continuous_gamma {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (gamma f g) :=
  (continuous_gradient hf).inner (continuous_gradient hg)

variable [FiniteDimensional ℝ E]

theorem weightedLaplacian_mul (U : E → ℝ) {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : E) :
    weightedLaplacian U (fun y => f y * g y) x =
      f x * weightedLaplacian U g x + g x * weightedLaplacian U f x + 2 * gamma f g x := by
  simp only [weightedLaplacian_apply, gamma_apply]
  rw [laplacian_mul hf hg x, gradient_mul (hf.differentiable (by norm_num) x)
    (hg.differentiable (by norm_num) x), inner_add_right, inner_smul_right, inner_smul_right]
  ring

theorem weightedLaplacian_comp (U : E → ℝ) {h h' h'' : ℝ → ℝ} {G : E → ℝ} (hG : ContDiff ℝ 2 G)
    (hh : ∀ y, HasDerivAt h (h' (G y)) (G y)) {x : E} (hh' : HasDerivAt h' (h'' (G x)) (G x)) :
    weightedLaplacian U (fun y => h (G y)) x =
      h' (G x) * weightedLaplacian U G x + h'' (G x) * gamma G G x := by
  simp only [weightedLaplacian_apply, gamma_self]
  rw [laplacian_comp hG hh hh', gradient_comp (hh x).differentiableAt
    ((hG.differentiable (by norm_num)) x), (hh x).deriv, inner_smul_right]
  ring

theorem gamma_eq_weightedLaplacian (U : E → ℝ) {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : E) :
    (weightedLaplacian U (fun y => f y * g y) x - f x * weightedLaplacian U g x -
          g x * weightedLaplacian U f x) /
        2 =
      gamma f g x := by
  rw [weightedLaplacian_mul U hf hg x]
  ring

def gammaTwo (U f : E → ℝ) (x : E) : ℝ :=
  weightedLaplacian U (fun y => gamma f f y) x / 2 - gamma f (weightedLaplacian U f) x

theorem gammaTwo_apply (U f : E → ℝ) (x : E) :
    gammaTwo U f x =
      weightedLaplacian U (fun y => gamma f f y) x / 2 - gamma f (weightedLaplacian U f) x := rfl

theorem gammaTwo_eq_expanded (U f : E → ℝ) (x : E) :
    gammaTwo U f x =
      (Laplacian.laplacian (fun y => ‖gradient f y‖ ^ 2) x -
            ⟪gradient U x, gradient (fun y => ‖gradient f y‖ ^ 2) x⟫) /
          2 -
        ⟪gradient f x,
          gradient (fun y => Laplacian.laplacian f y - ⟪gradient U y, gradient f y⟫) x⟫ := by
  simp only [gammaTwo_apply, gamma_self, weightedLaplacian_apply, gamma_apply]
  rfl

end Gamma

end FunctionalInequalities.Analysis.BakryEmery
