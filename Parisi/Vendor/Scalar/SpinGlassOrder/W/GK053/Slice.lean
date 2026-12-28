-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK053.Calculus

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK053

open SpinGlass.BP.GRID0 SpinGlass.BP.GK Set Filter
open scoped BigOperators Classical ContDiff

noncomputable section

variable {V : Type} [Fintype V]

theorem slice_bounds {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {Φ : P → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ s) (hs : UniqueDiffOn ℝ s) {B1 B2 : ℝ}
    (hB1 : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ 1 Φ s z‖ ≤ B1)
    (hB2 : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ 2 Φ s z‖ ≤ B2)
    (c0 : P) (L : (V → ℝ) →L[ℝ] P) (hL : ∀ v, ‖L v‖ ≤ ‖v‖)
    (hmaps : ∀ y, c0 + L y ∈ s) :
    ContDiff ℝ 2 (fun y ↦ Φ (c0 + L y)) ∧
      (∀ y, ‖fderiv ℝ (fun y ↦ Φ (c0 + L y)) y‖ ≤ B1) ∧
      (∀ y i j, |fieldHessian (fun y ↦ Φ (c0 + L y)) y i j| ≤ B2) := by
  have hΦd : ∀ z ∈ s, DifferentiableWithinAt ℝ Φ s z := fun z hz ↦
    (hΦ.differentiableOn (by norm_num)) z hz
  have hDc : ContDiffOn ℝ 1 (fderivWithin ℝ Φ s) s := hΦ.fderivWithin hs (by norm_num)
  have hDd : ∀ z ∈ s, DifferentiableWithinAt ℝ (fderivWithin ℝ Φ s) s z := fun z hz ↦
    (hDc.differentiableOn (by norm_num)) z hz
  have hA : ∀ z ∈ s, HasFDerivWithinAt Φ (fderivWithin ℝ Φ s z) s z := fun z hz ↦
    (hΦd z hz).hasFDerivWithinAt
  have hB : ∀ z ∈ s, HasFDerivWithinAt (fderivWithin ℝ Φ s)
      (fderivWithin ℝ (fderivWithin ℝ Φ s) s z) s z := fun z hz ↦
    (hDd z hz).hasFDerivWithinAt
  have hnormD : ∀ z ∈ s, ‖fderivWithin ℝ Φ s z‖ ≤ B1 := by
    intro z hz
    have := hB1 z hz
    rwa [norm_iteratedFDerivWithin_one Φ (hs z hz)] at this
  have hnormD2 : ∀ z ∈ s, ‖fderivWithin ℝ (fderivWithin ℝ Φ s) s z‖ ≤ B2 := by
    intro z hz
    have e := iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ) (n := 1) (f := Φ) hs hz
    have hnorm : ‖iteratedFDerivWithin ℝ (1 + 1) Φ s z‖ =
        ‖iteratedFDerivWithin ℝ 1 (fun y ↦ fderivWithin ℝ Φ s y) s z‖ := by
      rw [e, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [norm_iteratedFDerivWithin_one _ (hs z hz)] at hnorm
    rw [← hnorm]
    exact hB2 z hz
  have hι : ∀ y : V → ℝ, HasFDerivAt (fun y ↦ c0 + L y) L y := fun y ↦
    L.hasFDerivAt.const_add c0
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v ↦ by rw [one_mul]; exact hL v)
  have hh : ∀ y : V → ℝ, HasFDerivAt (fun y ↦ Φ (c0 + L y))
      ((fderivWithin ℝ Φ s (c0 + L y)).comp L) y := by
    intro y
    have h1 : HasFDerivWithinAt Φ (fderivWithin ℝ Φ s (c0 + L y)) s (c0 + L y) :=
      hA _ (hmaps y)
    have h2 := HasFDerivWithinAt.comp y h1
      ((hι y).hasFDerivWithinAt (s := (univ : Set (V → ℝ)))) (fun w _ ↦ hmaps w)
    exact hasFDerivWithinAt_univ.mp h2
  have hfd : ∀ y : V → ℝ, fderiv ℝ (fun y ↦ Φ (c0 + L y)) y =
      (fderivWithin ℝ Φ s (c0 + L y)).comp L := fun y ↦ (hh y).fderiv
  have hdiff : Differentiable ℝ (fun y ↦ Φ (c0 + L y)) := fun y ↦ (hh y).differentiableAt
  have hcd : ContDiff ℝ 2 (fun y ↦ Φ (c0 + L y)) := by
    have hΦ2 : ContDiffOn ℝ 2 Φ s := hΦ.of_le (by norm_num)
    exact ContDiffOn.comp_contDiff hΦ2 (contDiff_const.add L.contDiff) hmaps
  refine ⟨hcd, fun y ↦ ?_, fun y i j ↦ ?_⟩
  · rw [hfd y]
    have hz := hnormD _ (hmaps y)
    calc ‖(fderivWithin ℝ Φ s (c0 + L y)).comp L‖
        ≤ ‖fderivWithin ℝ Φ s (c0 + L y)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B1 * 1 := mul_le_mul hz hLn (norm_nonneg _) ((norm_nonneg _).trans hz)
      _ = B1 := mul_one _
  · have hpart : ∀ y' : V → ℝ, coordinatePartial (fun y ↦ Φ (c0 + L y)) y' i =
        fderivWithin ℝ Φ s (c0 + L y') (L (Pi.single i 1)) := by
      intro y'
      rw [coordinatePartial_eq_fderiv hdiff y' i, hfd y', ContinuousLinearMap.comp_apply]
    have hline : HasDerivAt (fun t ↦ c0 + L (Function.update y j t)) (L (Pi.single j 1))
        (y j) := by
      have := (L.hasFDerivAt.comp_hasDerivAt (y j) (hasDerivAt_update y j)).const_add c0
      exact this
    have hD2 : HasDerivWithinAt (fun t ↦ fderivWithin ℝ Φ s (c0 + L (Function.update y j t)))
        (fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y) (L (Pi.single j 1))) univ (y j) := by
      have h1 : HasFDerivWithinAt (fderivWithin ℝ Φ s)
          (fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y)) s
          (c0 + L (Function.update y j (y j))) := by
        rw [Function.update_eq_self]; exact hB _ (hmaps y)
      exact h1.comp_hasDerivWithinAt (y j) hline.hasDerivWithinAt (fun t _ ↦ hmaps _)
    have hD3 : HasDerivWithinAt
        (fun t ↦ fderivWithin ℝ Φ s (c0 + L (Function.update y j t)) (L (Pi.single i 1)))
        (fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y) (L (Pi.single j 1))
          (L (Pi.single i 1))) univ (y j) := by
      have := hD2.clm_apply (hasDerivWithinAt_const (y j) univ (L (Pi.single i 1)))
      simpa using this
    have hfH : fieldHessian (fun y ↦ Φ (c0 + L y)) y i j =
        fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y) (L (Pi.single j 1))
          (L (Pi.single i 1)) := by
      show coordinatePartial (fun y' ↦ coordinatePartial (fun y ↦ Φ (c0 + L y)) y' i) y j = _
      have hfun : (fun y' ↦ coordinatePartial (fun y ↦ Φ (c0 + L y)) y' i) =
          fun y' ↦ fderivWithin ℝ Φ s (c0 + L y') (L (Pi.single i 1)) :=
        funext hpart
      rw [hfun]
      unfold coordinatePartial
      exact ((hasDerivWithinAt_univ).mp hD3).deriv
    rw [hfH]
    have hz := hnormD2 _ (hmaps y)
    have hB2nn : 0 ≤ B2 := (norm_nonneg (fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y))).trans hz
    have hLj : ‖L (Pi.single j 1)‖ ≤ 1 := (hL _).trans (norm_single_one_le j)
    have hLi : ‖L (Pi.single i 1)‖ ≤ 1 := (hL _).trans (norm_single_one_le i)
    calc |fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y) (L (Pi.single j 1))
          (L (Pi.single i 1))|
        = ‖fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y) (L (Pi.single j 1))
          (L (Pi.single i 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderivWithin ℝ (fderivWithin ℝ Φ s) s (c0 + L y)‖ * ‖L (Pi.single j 1)‖ *
          ‖L (Pi.single i 1)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ B2 * 1 * 1 := by
          exact mul_le_mul (mul_le_mul hz hLj (norm_nonneg _) hB2nn) hLi (norm_nonneg _)
            (mul_nonneg hB2nn zero_le_one)
      _ = B2 := by ring

end

end SpinGlass.W.GK053
