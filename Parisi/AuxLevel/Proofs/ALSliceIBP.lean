module
public import Parisi.AuxLevel.Statements.Gaussian

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

private lemma update_norm_le_aux {J : Type} [Fintype J] [DecidableEq J]
    (z : J → ℝ) (i : J) (t : ℝ) :
    ‖Function.update z i t‖ ≤ ‖z‖ + |t| := by
  have hr : 0 ≤ ‖z‖ + |t| := by positivity
  refine (pi_norm_le_iff_of_nonneg hr).2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Real.norm_eq_abs]
    linarith [norm_nonneg z]
  · rw [Function.update_of_ne hj]
    have := norm_le_pi_norm z j
    linarith [abs_nonneg t]

private lemma slice_bound_aux {J : Type} [Fintype J] [DecidableEq J]
    {l f g : (J → ℝ) → ℝ} {C1 Bf Bg : ℝ} (hC1 : 0 < C1)
    (hl : ∀ w, |l w| ≤ C1 * (1 + ‖w‖)) (hf : ∀ w, |f w| ≤ Bf)
    (hg : ∀ w, |g w| ≤ Bg) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (z : J → ℝ) (i : J) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      |Real.exp (l (Function.update z i x)) * f (Function.update z i x)| +
        |Real.exp (l (Function.update z i x)) * g (Function.update z i x)| ≤
          Real.exp (C * (1 + |x|)) := by
  have ha : 0 ≤ C1 * (1 + ‖z‖) := mul_nonneg hC1.le (by positivity)
  refine ⟨Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1, by linarith, fun x => ?_⟩
  have hx : 0 ≤ |x| := abs_nonneg x
  have hnorm := update_norm_le_aux z i x
  have hlw : l (Function.update z i x) ≤ C1 * (1 + ‖z‖) + C1 * |x| := by
    have h2 : C1 * (1 + ‖Function.update z i x‖) ≤ C1 * (1 + (‖z‖ + |x|)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC1.le
    have h1 := hl (Function.update z i x)
    have h3 : C1 * (1 + (‖z‖ + |x|)) = C1 * (1 + ‖z‖) + C1 * |x| := by ring
    linarith [le_abs_self (l (Function.update z i x))]
  have hexp : Real.exp (l (Function.update z i x)) ≤
      Real.exp (C1 * (1 + ‖z‖) + C1 * |x|) :=
    Real.exp_le_exp.2 hlw
  have hpos : 0 < Real.exp (l (Function.update z i x)) := Real.exp_pos _
  have hsum : |Real.exp (l (Function.update z i x)) * f (Function.update z i x)| +
      |Real.exp (l (Function.update z i x)) * g (Function.update z i x)| ≤
        Real.exp (l (Function.update z i x)) * (Bf + Bg) := by
    rw [abs_mul, abs_mul, abs_of_pos hpos, mul_add]
    have e1 := mul_le_mul_of_nonneg_left (hf (Function.update z i x)) hpos.le
    have e2 := mul_le_mul_of_nonneg_left (hg (Function.update z i x)) hpos.le
    linarith
  have hMle : Bf + Bg ≤ Real.exp (Bf + Bg) := by
    linarith [Real.add_one_le_exp (Bf + Bg)]
  have h4 : Real.exp (l (Function.update z i x)) * (Bf + Bg) ≤
      Real.exp (C1 * (1 + ‖z‖) + C1 * |x| + (Bf + Bg)) := by
    rw [Real.exp_add]
    exact mul_le_mul hexp hMle (by linarith) (Real.exp_pos _).le
  have hC : C1 * |x| ≤ (Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1) * |x| :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  have h5 : C1 * (1 + ‖z‖) + C1 * |x| + (Bf + Bg) ≤
      (Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1) * (1 + |x|) := by
    have h6 : (Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1) * (1 + |x|) =
        (Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1) +
          (Bf + Bg + C1 * (1 + ‖z‖) + C1 + 1) * |x| := by ring
    linarith
  calc _ ≤ _ := hsum
    _ ≤ _ := h4
    _ ≤ _ := Real.exp_le_exp.2 h5

public theorem ALSliceIBP : Parisi.ALSliceIBPStatement := by
  unfold Parisi.ALSliceIBPStatement
  intro hStein J _ _ i l f g hl hf hg hs z
  unfold Parisi.alGrowth at hl
  unfold Parisi.alBounded at hf hg
  unfold Parisi.alSlice at hs
  obtain ⟨C1, hC1, hlC⟩ := hl
  obtain ⟨_, Bf, hBf, hfB⟩ := hf
  obtain ⟨_, Bg, hBg, hgB⟩ := hg
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ,
      H = fun t => Real.exp (l (Function.update z i t)) * f (Function.update z i t) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ,
      G = fun t => Real.exp (l (Function.update z i t)) * g (Function.update z i t) :=
    ⟨_, rfl⟩
  have hcd : ContDiff ℝ 1 H := by
    rw [hH]
    exact (hs z).1
  have hdH : ∀ t, HasDerivAt H (G t) t := by
    intro t
    rw [hH, hG]
    exact (hs z).2 t
  have hderiv : ∀ t, deriv H t = G t := fun t => (hdH t).deriv
  obtain ⟨C, hC, hbd⟩ := slice_bound_aux hC1 hlC hfB hgB hBf.le hBg.le z i
  have hbound : ∀ x, |H x| + |deriv H x| ≤ Real.exp (C * (1 + |x|)) := by
    intro x
    rw [hderiv x, hH, hG]
    exact hbd x
  obtain ⟨k1, k2, k3⟩ := hStein H hcd ⟨C, hC, hbound⟩
  have hdG : deriv H = G := funext hderiv
  rw [hdG] at k2 k3
  have hint : (fun t => Real.exp (l (Function.update z i t)) *
      (f (Function.update z i t) * Function.update z i t i - g (Function.update z i t))) =
        fun t => t * H t - G t := by
    funext t
    simp only [hH, hG, Function.update_self]
    ring
  show ∫ t, Real.exp (l (Function.update z i t)) *
      (f (Function.update z i t) * Function.update z i t i - g (Function.update z i t))
      ∂Parisi.standard = 0
  rw [hint, integral_sub k1 k2, k3, sub_self]

end Parisi.AuxLevel.Proofs
