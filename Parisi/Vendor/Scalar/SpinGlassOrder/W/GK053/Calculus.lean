-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK053

open SpinGlass.BP.GRID0 SpinGlass.BP.GK Set Filter
open scoped BigOperators Classical ContDiff

noncomputable section

variable {V : Type} [Fintype V]

theorem hasDerivAt_update (y : V → ℝ) (j : V) :
    HasDerivAt (fun s : ℝ ↦ Function.update y j s) (Pi.single j 1) (y j) := by
  have hfun : (fun s : ℝ ↦ Function.update y j s) =
      fun s ↦ y + (s - y j) • (Pi.single j 1 : V → ℝ) := by
    funext s k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [hfun]
  simpa using (((hasDerivAt_id (y j)).sub_const (y j)).smul_const
    (Pi.single j (1 : ℝ) : V → ℝ)).const_add y

theorem coordinatePartial_eq_fderiv {f : (V → ℝ) → ℝ} (hf : Differentiable ℝ f) (y : V → ℝ)
    (i : V) : coordinatePartial f y i = fderiv ℝ f y (Pi.single i 1) := by
  unfold coordinatePartial
  have hpath : HasDerivAt (fun s : ℝ ↦ Function.update y i s) (Pi.single i 1) (y i) := by
    have hfun : (fun s : ℝ ↦ Function.update y i s) =
        fun s ↦ y + (s - y i) • (Pi.single i 1 : V → ℝ) := by
      funext s k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [hfun]
    simpa using (((hasDerivAt_id (y i)).sub_const (y i)).smul_const
      (Pi.single i (1 : ℝ) : V → ℝ)).const_add y
  have hy : DifferentiableAt ℝ f (Function.update y i (y i)) := by
    rw [Function.update_eq_self]; exact hf y
  have h := hy.hasFDerivAt.comp_hasDerivAt (y i) hpath
  simp only [Function.update_eq_self] at h
  exact h.deriv

theorem hasDerivAt_line {g : (V → ℝ) → ℝ} (hg : Differentiable ℝ g) (y : V → ℝ) (j : V) :
    HasDerivAt (fun t : ℝ ↦ g (Function.update y j t)) (coordinatePartial g y j) (y j) := by
  rw [coordinatePartial_eq_fderiv hg y j]
  have hpath : HasDerivAt (fun s : ℝ ↦ Function.update y j s) (Pi.single j 1) (y j) := by
    have hfun : (fun s : ℝ ↦ Function.update y j s) =
        fun s ↦ y + (s - y j) • (Pi.single j 1 : V → ℝ) := by
      funext s k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hfun]
    simpa using (((hasDerivAt_id (y j)).sub_const (y j)).smul_const
      (Pi.single j (1 : ℝ) : V → ℝ)).const_add y
  have hy : DifferentiableAt ℝ g (Function.update y j (y j)) := by
    rw [Function.update_eq_self]; exact hg y
  have h := hy.hasFDerivAt.comp_hasDerivAt (y j) hpath
  simp only [Function.update_eq_self] at h
  exact h

theorem hasDerivAt_fieldHessian {g : (V → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (y : V → ℝ) (i j : V) :
    HasDerivAt (fun t : ℝ ↦ coordinatePartial g (Function.update y j t) i)
      (fieldHessian g y i j) (y j) := by
  have hD : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hφ : Differentiable ℝ (fun z ↦ coordinatePartial g z i) := by
    have hfun : (fun z ↦ coordinatePartial g z i) = fun z ↦ fderiv ℝ g z (Pi.single i 1) :=
      funext fun z ↦ coordinatePartial_eq_fderiv hD z i
    rw [hfun]
    exact fun z ↦ (hD1 z).clm_apply (differentiableAt_const _)
  exact hasDerivAt_line hφ y j

theorem norm_single_one_le (i : V) : ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem fieldLaplacian_eq_sum (f : (V → ℝ) → ℝ) (x : V → ℝ) :
    fieldLaplacian f x = ∑ i, fieldHessian f x i i := rfl

theorem coordinatePartial_exp {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (a : ℝ) (y : V → ℝ)
    (i : V) :
    coordinatePartial (fun z ↦ Real.exp (a * F z)) y i =
      Real.exp (a * F y) * (a * coordinatePartial F y i) := by
  have hD : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h := ((hasDerivAt_line hD y i).const_mul a).exp
  simp only [Function.update_eq_self] at h
  have key : coordinatePartial (fun z ↦ Real.exp (a * F z)) y i =
      deriv (fun s ↦ Real.exp (a * F (Function.update y i s))) (y i) := rfl
  exact key.trans h.deriv

theorem fieldHessian_exp {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (a : ℝ) (y : V → ℝ)
    (i j : V) :
    fieldHessian (fun z ↦ Real.exp (a * F z)) y i j =
      Real.exp (a * F y) * ((a * coordinatePartial F y j) * (a * coordinatePartial F y i) +
        a * fieldHessian F y i j) := by
  have hfun : (fun z ↦ coordinatePartial (fun w ↦ Real.exp (a * F w)) z i) =
      fun z ↦ Real.exp (a * F z) * (a * coordinatePartial F z i) :=
    funext fun z ↦ coordinatePartial_exp hF a z i
  show coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ Real.exp (a * F w)) z i) y j = _
  rw [hfun]
  have hD : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h1 := ((hasDerivAt_line hD y j).const_mul a).exp
  have h2 := (hasDerivAt_fieldHessian hF y i j).const_mul a
  have h := h1.mul h2
  simp only [Function.update_eq_self] at h
  have key : coordinatePartial (fun z ↦ Real.exp (a * F z) * (a * coordinatePartial F z i)) y j =
      deriv (fun s ↦ Real.exp (a * F (Function.update y j s)) *
        (a * coordinatePartial F (Function.update y j s) i)) (y j) := rfl
  refine Eq.trans key (Eq.trans h.deriv ?_)
  ring

theorem coordinatePartial_log {G : (V → ℝ) → ℝ} (hG : ContDiff ℝ 2 G) (hpos : ∀ y, 0 < G y)
    (a : ℝ) (y : V → ℝ) (i : V) :
    coordinatePartial (fun z ↦ a⁻¹ * Real.log (G z)) y i =
      a⁻¹ * (coordinatePartial G y i / G y) := by
  have hD : Differentiable ℝ G := hG.differentiable (by norm_num)
  have h := (((hasDerivAt_line hD y i).log (hpos _).ne').const_mul a⁻¹)
  simp only [Function.update_eq_self] at h
  have key : coordinatePartial (fun z ↦ a⁻¹ * Real.log (G z)) y i =
      deriv (fun s ↦ a⁻¹ * Real.log (G (Function.update y i s))) (y i) := rfl
  exact key.trans h.deriv

theorem fieldHessian_log {G : (V → ℝ) → ℝ} (hG : ContDiff ℝ 2 G) (hpos : ∀ y, 0 < G y)
    (a : ℝ) (y : V → ℝ) (i j : V) :
    fieldHessian (fun z ↦ a⁻¹ * Real.log (G z)) y i j =
      a⁻¹ * ((fieldHessian G y i j * G y - coordinatePartial G y i * coordinatePartial G y j) /
        (G y) ^ 2) := by
  have hD : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hfun : (fun z ↦ coordinatePartial (fun w ↦ a⁻¹ * Real.log (G w)) z i) =
      fun z ↦ a⁻¹ * (coordinatePartial G z i / G z) :=
    funext fun z ↦ coordinatePartial_log hG hpos a z i
  show coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ a⁻¹ * Real.log (G w)) z i) y j = _
  rw [hfun]
  have h := (((hasDerivAt_fieldHessian hG y i j).div (hasDerivAt_line hD y j) (hpos _).ne').const_mul a⁻¹)
  simp only [Function.update_eq_self] at h
  have key : coordinatePartial (fun z ↦ a⁻¹ * (coordinatePartial G z i / G z)) y j =
      deriv (fun s ↦ a⁻¹ * (coordinatePartial G (Function.update y j s) i /
        G (Function.update y j s))) (y j) := rfl
  exact key.trans h.deriv

theorem log_heat_identity {G : (V → ℝ) → ℝ} (hG : ContDiff ℝ 2 G) (hpos : ∀ y, 0 < G y)
    {a : ℝ} (ha : a ≠ 0) (x : V → ℝ) :
    fieldLaplacian (fun z ↦ a⁻¹ * Real.log (G z)) x +
        a * ∑ i, (coordinatePartial (fun z ↦ a⁻¹ * Real.log (G z)) x i) ^ 2 =
      a⁻¹ * (fieldLaplacian G x / G x) := by
  have hG0 : G x ≠ 0 := (hpos x).ne'
  rw [fieldLaplacian_eq_sum, fieldLaplacian_eq_sum]
  simp only [coordinatePartial_log hG hpos a, fieldHessian_log hG hpos a]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp
  ring

theorem abs_le_growth {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {B : ℝ}
    (hD : ∀ y, ‖fderiv ℝ F y‖ ≤ B) (x : V → ℝ) :
    |F x| ≤ |F 0| + B * ‖x‖ := by
  have hdiff : ∀ y ∈ (univ : Set (V → ℝ)), DifferentiableAt ℝ F y :=
    fun y _ ↦ (hF.differentiable (by norm_num)) y
  have h := (convex_univ).norm_image_sub_le_of_norm_fderiv_le hdiff (fun y _ ↦ hD y)
    (mem_univ 0) (mem_univ x)
  have h' : |F x - F 0| ≤ B * ‖x‖ := by
    have := h
    rw [sub_zero, Real.norm_eq_abs] at this
    simpa [Real.norm_eq_abs] using this
  have := abs_sub_abs_le_abs_sub (F x) (F 0)
  linarith

theorem coord_le {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {B : ℝ}
    (hD : ∀ y, ‖fderiv ℝ F y‖ ≤ B) (x : V → ℝ) (i : V) :
    |coordinatePartial F x i| ≤ B := by
  have hD1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  rw [coordinatePartial_eq_fderiv hD1 x i, ← Real.norm_eq_abs]
  have h1 := (fderiv ℝ F x).le_opNorm (Pi.single i (1 : ℝ) : V → ℝ)
  have h2 := norm_single_one_le (V := V) i
  have h3 := hD x
  calc ‖fderiv ℝ F x (Pi.single i (1 : ℝ))‖ ≤ ‖fderiv ℝ F x‖ * ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ := h1
    _ ≤ B * 1 := mul_le_mul h3 h2 (norm_nonneg _) ((norm_nonneg _).trans h3)
    _ = B := mul_one B

theorem isHeatTest_of_bounds {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ y, ‖fderiv ℝ F y‖ ≤ B) (hH : ∀ y i j, |fieldHessian F y i j| ≤ B) :
    IsHeatTest F := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = |F 0| + B + 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by have := abs_nonneg (F 0); rw [hCdef]; linarith
  have hC0 : 0 ≤ C := by linarith
  have hCB : B ≤ C := by have := abs_nonneg (F 0); rw [hCdef]; linarith
  have hCF : |F 0| ≤ C := by have := abs_nonneg (F 0); rw [hCdef]; linarith
  have hC2 : C ≤ C * C := by nlinarith
  refine ⟨hF, C, hC0, fun x ↦ ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · have hgrow := abs_le_growth hF hD x
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    have hexp : 1 + C * ‖x‖ ≤ Real.exp (C * ‖x‖) := by
      linarith [Real.add_one_le_exp (C * ‖x‖)]
    have hxB : B * ‖x‖ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hCB hx
    have hxC : C * ‖x‖ ≤ C * C * ‖x‖ := mul_le_mul_of_nonneg_right hC2 hx
    have hmul : C * (1 + C * ‖x‖) ≤ C * Real.exp (C * ‖x‖) :=
      mul_le_mul_of_nonneg_left hexp hC0
    have hexpand : C * (1 + C * ‖x‖) = C + C * C * ‖x‖ := by ring
    linarith
  · have h1 : 1 ≤ Real.exp (C * ‖x‖) := Real.one_le_exp (by positivity)
    exact le_trans (le_trans (coord_le hF hD x i) hCB) (le_mul_of_one_le_right hC0 h1)
  · have h1 : 1 ≤ Real.exp (C * ‖x‖) := Real.one_le_exp (by positivity)
    exact le_trans (le_trans (hH x i j) hCB) (le_mul_of_one_le_right hC0 h1)

theorem isHeatTest_exp {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ y, ‖fderiv ℝ F y‖ ≤ B) (hH : ∀ y i j, |fieldHessian F y i j| ≤ B) (a : ℝ) :
    IsHeatTest (fun z ↦ Real.exp (a * F z)) := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = |a| := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; exact abs_nonneg a
  obtain ⟨K, hKdef⟩ : ∃ K, K = A * B + (A * B) ^ 2 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have hAB : A * B ≤ K := by rw [hKdef]; nlinarith [sq_nonneg (A * B)]
  obtain ⟨D, hDdef⟩ : ∃ D, D = (Real.exp (A * |F 0|) + 1) * (1 + K + A * B) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hAB0 : 0 ≤ A * B := mul_nonneg hA hB
  have hepos : 0 ≤ Real.exp (A * |F 0|) := (Real.exp_pos _).le
  have hpos1 : 1 ≤ 1 + K + A * B := by linarith
  have hexpA : Real.exp (A * |F 0|) ≤ D := by
    rw [hDdef]
    calc Real.exp (A * |F 0|) ≤ Real.exp (A * |F 0|) + 1 := by linarith
      _ = (Real.exp (A * |F 0|) + 1) * 1 := (mul_one _).symm
      _ ≤ (Real.exp (A * |F 0|) + 1) * (1 + K + A * B) :=
          mul_le_mul_of_nonneg_left hpos1 (by linarith)
  have hKD : Real.exp (A * |F 0|) * K ≤ D := by
    rw [hDdef]
    calc Real.exp (A * |F 0|) * K ≤ (Real.exp (A * |F 0|) + 1) * K :=
          mul_le_mul_of_nonneg_right (by linarith) hK
      _ ≤ (Real.exp (A * |F 0|) + 1) * (1 + K + A * B) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hABD : A * B ≤ D := by
    rw [hDdef]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
  refine ⟨ContDiff.exp (contDiff_const.mul hF), D, hD0, fun x ↦ ?_⟩
  have hgrow := abs_le_growth hF hD x
  have hM : Real.exp (a * F x) ≤ Real.exp (A * |F 0|) * Real.exp (D * ‖x‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : a * F x ≤ A * |F x| := by
      calc a * F x ≤ |a * F x| := le_abs_self _
        _ = A * |F x| := by rw [abs_mul, hAdef]
    have h2 : A * |F x| ≤ A * (|F 0| + B * ‖x‖) := mul_le_mul_of_nonneg_left hgrow hA
    have h4 : A * B * ‖x‖ ≤ D * ‖x‖ := mul_le_mul_of_nonneg_right hABD (norm_nonneg x)
    nlinarith
  have hE : Real.exp (A * |F 0|) * Real.exp (D * ‖x‖) ≤ D * Real.exp (D * ‖x‖) :=
    mul_le_mul_of_nonneg_right hexpA (Real.exp_pos _).le
  have hMnn : 0 ≤ Real.exp (a * F x) := (Real.exp_pos _).le
  have hMK : Real.exp (a * F x) * K ≤ D * Real.exp (D * ‖x‖) := by
    calc Real.exp (a * F x) * K ≤ (Real.exp (A * |F 0|) * Real.exp (D * ‖x‖)) * K :=
          mul_le_mul_of_nonneg_right hM hK
      _ = (Real.exp (A * |F 0|) * K) * Real.exp (D * ‖x‖) := by ring
      _ ≤ D * Real.exp (D * ‖x‖) := mul_le_mul_of_nonneg_right hKD (Real.exp_pos _).le
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact le_trans hM hE
  · have hc : |a * coordinatePartial F x i| ≤ K := by
      rw [abs_mul, ← hAdef]
      have := coord_le hF hD x i
      calc A * |coordinatePartial F x i| ≤ A * B := mul_le_mul_of_nonneg_left this hA
        _ ≤ K := hAB
    rw [coordinatePartial_exp hF a x i, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (a * F x) * |a * coordinatePartial F x i| ≤ Real.exp (a * F x) * K :=
          mul_le_mul_of_nonneg_left hc hMnn
      _ ≤ D * Real.exp (D * ‖x‖) := hMK
  · have hp1 : |a * coordinatePartial F x j| ≤ A * B := by
      rw [abs_mul, ← hAdef]; exact mul_le_mul_of_nonneg_left (coord_le hF hD x j) hA
    have hp2 : |a * coordinatePartial F x i| ≤ A * B := by
      rw [abs_mul, ← hAdef]; exact mul_le_mul_of_nonneg_left (coord_le hF hD x i) hA
    have hp3 : |a * fieldHessian F x i j| ≤ A * B := by
      rw [abs_mul, ← hAdef]; exact mul_le_mul_of_nonneg_left (hH x i j) hA
    have hsum : |(a * coordinatePartial F x j) * (a * coordinatePartial F x i) +
        a * fieldHessian F x i j| ≤ K := by
      calc _ ≤ |(a * coordinatePartial F x j) * (a * coordinatePartial F x i)| +
            |a * fieldHessian F x i j| := abs_add_le _ _
        _ = |a * coordinatePartial F x j| * |a * coordinatePartial F x i| +
            |a * fieldHessian F x i j| := by rw [abs_mul]
        _ ≤ (A * B) * (A * B) + A * B :=
            add_le_add (mul_le_mul hp1 hp2 (abs_nonneg _) (mul_nonneg hA hB)) hp3
        _ ≤ K := by rw [hKdef]; nlinarith
    rw [fieldHessian_exp hF a x i j, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (a * F x) * |(a * coordinatePartial F x j) * (a * coordinatePartial F x i) +
          a * fieldHessian F x i j| ≤ Real.exp (a * F x) * K :=
          mul_le_mul_of_nonneg_left hsum hMnn
      _ ≤ D * Real.exp (D * ‖x‖) := hMK

end

end SpinGlass.W.GK053
