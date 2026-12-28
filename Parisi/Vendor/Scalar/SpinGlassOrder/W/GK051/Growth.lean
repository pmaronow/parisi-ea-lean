-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK051

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical

noncomputable section

instance standardNormal_isProbabilityMeasure : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

section Gaussian

variable {V : Type} [Fintype V]

theorem exp_norm_le_prod (C : ℝ) (hC : 0 ≤ C) (z : V → ℝ) :
    Real.exp (C * ‖z‖) ≤ ∏ i, (Real.exp (C * z i) + Real.exp ((-C) * z i)) := by
  have hnorm : ‖z‖ ≤ ∑ i, |z i| := by
    refine (pi_norm_le_iff_of_nonneg (x := z) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i))).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j ↦ |z j|) (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  calc Real.exp (C * ‖z‖)
      ≤ Real.exp (C * ∑ i, |z i|) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm hC)
    _ = ∏ i, Real.exp (C * |z i|) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i, (Real.exp (C * z i) + Real.exp ((-C) * z i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact (Real.exp_pos _).le
        · intro i _
          have hp₁ : 0 < Real.exp (C * z i) := Real.exp_pos _
          have hp₂ : 0 < Real.exp ((-C) * z i) := Real.exp_pos _
          rcases abs_choice (z i) with h | h
          · rw [h]
            linarith
          · rw [h]
            have e : C * -z i = (-C) * z i := by ring
            rw [e]
            linarith

theorem envelope_integrable (C : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (C * t) + Real.exp ((-C) * t)) SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  exact (ProbabilityTheory.integrable_exp_mul_gaussianReal C).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-C))

theorem integrable_exp_norm (κ : ℝ) :
    Integrable (fun z : V → ℝ ↦ Real.exp (κ * ‖z‖)) (SpinGlass.standardGaussianVector V) := by
  have hprod : Integrable (fun z : V → ℝ ↦ ∏ i, (Real.exp (|κ| * z i) + Real.exp ((-|κ|) * z i)))
      (SpinGlass.standardGaussianVector V) := by
    unfold SpinGlass.standardGaussianVector
    exact Integrable.fintype_prod fun _ ↦ envelope_integrable |κ|
  refine Integrable.mono' hprod ?_ (Eventually.of_forall fun z ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self κ) (norm_nonneg z))) ?_
    exact exp_norm_le_prod |κ| (abs_nonneg κ) z

theorem integrable_norm : Integrable (fun z : V → ℝ ↦ ‖z‖) (SpinGlass.standardGaussianVector V) := by
  refine Integrable.mono' (integrable_exp_norm (V := V) 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg z), one_mul]
  linarith [Real.add_one_le_exp ‖z‖]

def gaussExpMoment (t : ℝ) : ℝ :=
  ∫ z : V → ℝ, Real.exp (t * ‖z‖) ∂(SpinGlass.standardGaussianVector V)

theorem gaussExpMoment_pos (t : ℝ) : 0 < gaussExpMoment (V := V) t := by
  unfold gaussExpMoment
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) (integrable_exp_norm t)]
  have hsupp : Function.support (fun z : V → ℝ ↦ Real.exp (t * ‖z‖)) = univ := by
    ext z
    simp [Real.exp_ne_zero]
  rw [hsupp]
  simp

end Gaussian

section Shift

variable {V : Type} [Fintype V]

theorem norm_shift_le (y z : V → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(fun i : V ↦ y i + s * z i)‖ ≤ ‖y‖ + s * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg y) (mul_nonneg hs (norm_nonneg z)))).2
    fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hy : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
  have hz : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
  calc |y i + s * z i| ≤ |y i| + |s * z i| := abs_add_le _ _
    _ = |y i| + s * |z i| := by rw [abs_mul, abs_of_nonneg hs]
    _ ≤ ‖y‖ + s * ‖z‖ := by gcongr

theorem shift_bound {G : (V → ℝ) → ℝ} {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (hb : ∀ w, |G w| ≤ E * Real.exp (κ * ‖w‖)) (ρ : ℝ) (y z : V → ℝ) :
    |G (fun i : V ↦ y i + Real.sqrt ρ * z i)| ≤
      E * Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖) := by
  have hs := Real.sqrt_nonneg ρ
  refine (hb _).trans ?_
  have hn := norm_shift_le y z hs
  have h1 : Real.exp (κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖) ≤
      Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    calc κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖ ≤ κ * (‖y‖ + Real.sqrt ρ * ‖z‖) :=
          mul_le_mul_of_nonneg_left hn hκ
      _ = κ * ‖y‖ + κ * Real.sqrt ρ * ‖z‖ := by ring
  calc E * Real.exp (κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖)
      ≤ E * (Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖)) :=
        mul_le_mul_of_nonneg_left h1 hE
    _ = E * Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖) := by ring

theorem integrable_shift {G : (V → ℝ) → ℝ} (hG : Continuous G) {E κ : ℝ} (hE : 0 ≤ E)
    (hκ : 0 ≤ κ) (hb : ∀ w, |G w| ≤ E * Real.exp (κ * ‖w‖)) (ρ : ℝ) (y : V → ℝ) :
    Integrable (fun z : V → ℝ ↦ G (fun i : V ↦ y i + Real.sqrt ρ * z i))
      (SpinGlass.standardGaussianVector V) := by
  refine Integrable.mono' ((integrable_exp_norm (V := V) (κ * Real.sqrt ρ)).const_mul
    (E * Real.exp (κ * ‖y‖))) ?_ (Eventually.of_forall fun z ↦ ?_)
  · exact (hG.comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact shift_bound hE hκ hb ρ y z

theorem continuous_heat {G : (V → ℝ) → ℝ} (hG : Continuous G) {E κ : ℝ} (hE : 0 ≤ E)
    (hκ : 0 ≤ κ) (hb : ∀ w, |G w| ≤ E * Real.exp (κ * ‖w‖)) (ρ : ℝ) :
    Continuous (fun y : V → ℝ ↦ SpinGlass.gridHeat ρ G y) := by
  rw [continuous_iff_continuousAt]
  intro y0
  unfold SpinGlass.gridHeat
  refine continuousAt_of_dominated
    (bound := fun z : V → ℝ ↦ E * Real.exp (κ * (‖y0‖ + 1)) * Real.exp (κ * Real.sqrt ρ * ‖z‖))
    (Eventually.of_forall fun y ↦ (hG.comp (by fun_prop)).aestronglyMeasurable) ?_ ?_
    (Eventually.of_forall fun z ↦ (hG.comp (by fun_prop)).continuousAt)
  · filter_upwards [Metric.ball_mem_nhds y0 one_pos] with y hy
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs]
    refine (shift_bound hE hκ hb ρ y z).trans ?_
    have hn : ‖y‖ ≤ ‖y0‖ + 1 := by
      have h1 := norm_sub_norm_le y y0
      have h2 : ‖y - y0‖ < 1 := by simpa [dist_eq_norm] using hy
      linarith
    have hexp : Real.exp (κ * ‖y‖) ≤ Real.exp (κ * (‖y0‖ + 1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn hκ)
    have hpos : 0 ≤ Real.exp (κ * Real.sqrt ρ * ‖z‖) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hE) hpos
  · exact (integrable_exp_norm (V := V) (κ * Real.sqrt ρ)).const_mul _

theorem heat_upper {G : (V → ℝ) → ℝ} {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (hb : ∀ w, |G w| ≤ E * Real.exp (κ * ‖w‖)) (ρ : ℝ) (y : V → ℝ) :
    |SpinGlass.gridHeat ρ G y| ≤
      E * Real.exp (κ * ‖y‖) * gaussExpMoment (V := V) (κ * Real.sqrt ρ) := by
  unfold SpinGlass.gridHeat
  have hint : Integrable
      (fun z : V → ℝ ↦ E * Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖))
      (SpinGlass.standardGaussianVector V) :=
    (integrable_exp_norm (V := V) (κ * Real.sqrt ρ)).const_mul _
  have h : ‖∫ z : V → ℝ, G (fun i : V ↦ y i + Real.sqrt ρ * z i) ∂(SpinGlass.standardGaussianVector V)‖ ≤
      ∫ z : V → ℝ, E * Real.exp (κ * ‖y‖) * Real.exp (κ * Real.sqrt ρ * ‖z‖)
        ∂(SpinGlass.standardGaussianVector V) :=
    norm_integral_le_of_norm_le hint (Eventually.of_forall fun z ↦ shift_bound hE hκ hb ρ y z)
  rw [integral_const_mul, Real.norm_eq_abs] at h
  unfold gaussExpMoment
  exact h

theorem heat_lower {G : (V → ℝ) → ℝ} {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 ≤ κ)
    (hb : ∀ w, |G w| ≤ E * Real.exp (κ * ‖w‖)) (hG : Continuous G) {D : ℝ} (hD : 0 ≤ D)
    (hlow : ∀ w, D * Real.exp (-κ * ‖w‖) ≤ G w) (ρ : ℝ) (y : V → ℝ) :
    D * Real.exp (-κ * ‖y‖) * gaussExpMoment (V := V) (-κ * Real.sqrt ρ) ≤
      SpinGlass.gridHeat ρ G y := by
  unfold SpinGlass.gridHeat
  have hs := Real.sqrt_nonneg ρ
  have hint : Integrable
      (fun z : V → ℝ ↦ D * Real.exp (-κ * ‖y‖) * Real.exp (-κ * Real.sqrt ρ * ‖z‖))
      (SpinGlass.standardGaussianVector V) :=
    (integrable_exp_norm (V := V) (-κ * Real.sqrt ρ)).const_mul _
  have hpt : ∀ z : V → ℝ, D * Real.exp (-κ * ‖y‖) * Real.exp (-κ * Real.sqrt ρ * ‖z‖) ≤
      G (fun i : V ↦ y i + Real.sqrt ρ * z i) := by
    intro z
    have hn := norm_shift_le y z hs
    have h1 : Real.exp (-κ * ‖y‖) * Real.exp (-κ * Real.sqrt ρ * ‖z‖) ≤
        Real.exp (-κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      calc -κ * ‖y‖ + -κ * Real.sqrt ρ * ‖z‖ = -κ * (‖y‖ + Real.sqrt ρ * ‖z‖) := by ring
        _ ≤ -κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖ :=
          mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hκ)
    calc D * Real.exp (-κ * ‖y‖) * Real.exp (-κ * Real.sqrt ρ * ‖z‖)
        = D * (Real.exp (-κ * ‖y‖) * Real.exp (-κ * Real.sqrt ρ * ‖z‖)) := by ring
      _ ≤ D * Real.exp (-κ * ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖) :=
          mul_le_mul_of_nonneg_left h1 hD
      _ ≤ G (fun i : V ↦ y i + Real.sqrt ρ * z i) := hlow _
  have hmono := integral_mono hint (integrable_shift hG hE hκ hb ρ y) hpt
  rw [integral_const_mul] at hmono
  unfold gaussExpMoment
  exact hmono

end Shift

section Lin

variable {V : Type} [Fintype V]

abbrev LinBound (F : (V → ℝ) → ℝ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |F w| ≤ C * (1 + ‖w‖)

theorem linBound_exp {F : (V → ℝ) → ℝ} (hF : LinBound F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |F w| ≤ C * Real.exp (1 * ‖w‖) := by
  obtain ⟨_, C, hC, hb⟩ := hF
  refine ⟨C, hC, fun w ↦ (hb w).trans ?_⟩
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖w‖]) hC

theorem heat_linBound {F : (V → ℝ) → ℝ} (hF : LinBound F) (ρ : ℝ) :
    LinBound (fun y : V → ℝ ↦ SpinGlass.gridHeat ρ F y) := by
  obtain ⟨hcont, C, hC, hb⟩ := hF
  obtain ⟨C', hC', hb'⟩ := linBound_exp (V := V) ⟨hcont, C, hC, hb⟩
  refine ⟨continuous_heat hcont hC' (by norm_num) hb' ρ, ?_⟩
  have hs := Real.sqrt_nonneg ρ
  have hm0 : 0 ≤ ∫ z : V → ℝ, ‖z‖ ∂(SpinGlass.standardGaussianVector V) :=
    integral_nonneg fun z ↦ norm_nonneg z
  refine ⟨C + C * Real.sqrt ρ * ∫ z : V → ℝ, ‖z‖ ∂(SpinGlass.standardGaussianVector V),
    by positivity, fun y ↦ ?_⟩
  dsimp only
  unfold SpinGlass.gridHeat
  have hint : Integrable (fun z : V → ℝ ↦ C * (1 + ‖y‖) + (C * Real.sqrt ρ) * ‖z‖)
      (SpinGlass.standardGaussianVector V) :=
    (integrable_const (C * (1 + ‖y‖))).add (integrable_norm.const_mul (C * Real.sqrt ρ))
  have hpt2 : ∀ z : V → ℝ, ‖F (fun i : V ↦ y i + Real.sqrt ρ * z i)‖ ≤
      C * (1 + ‖y‖) + (C * Real.sqrt ρ) * ‖z‖ := by
    intro z
    rw [Real.norm_eq_abs]
    refine (hb _).trans ?_
    have hn := norm_shift_le (V := V) y z hs
    have := mul_le_mul_of_nonneg_left (show 1 + ‖(fun i : V ↦ y i + Real.sqrt ρ * z i)‖ ≤
      1 + (‖y‖ + Real.sqrt ρ * ‖z‖) by linarith) hC
    nlinarith
  have h := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt2)
  have hval : ∫ z : V → ℝ, (C * (1 + ‖y‖) + (C * Real.sqrt ρ) * ‖z‖)
      ∂(SpinGlass.standardGaussianVector V) =
        C * (1 + ‖y‖) + C * Real.sqrt ρ * ∫ z : V → ℝ, ‖z‖ ∂(SpinGlass.standardGaussianVector V) := by
    rw [integral_add (integrable_const _) (integrable_norm.const_mul _), integral_const,
      integral_const_mul]
    simp [mul_assoc]
  rw [hval, Real.norm_eq_abs] at h
  have hnn : 0 ≤ C * Real.sqrt ρ * ∫ z : V → ℝ, ‖z‖ ∂(SpinGlass.standardGaussianVector V) := by
    positivity
  nlinarith [norm_nonneg y]

end Lin

section Recursion

variable {V : Type} [Fintype V]

theorem heat_exp_log_linBound {F : (V → ℝ) → ℝ} (hF : LinBound F) {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    LinBound (fun y : V → ℝ ↦
      a⁻¹ * Real.log (SpinGlass.gridHeat ρ (fun w ↦ Real.exp (a * F w)) y)) := by
  obtain ⟨hcont, C, hC, hb⟩ := hF
  have hκ0 : 0 ≤ |a| * C := mul_nonneg (abs_nonneg a) hC

  have hsand : ∀ w, |a * F w| ≤ |a| * C + |a| * C * ‖w‖ := by
    intro w
    rw [abs_mul]
    calc |a| * |F w| ≤ |a| * (C * (1 + ‖w‖)) := mul_le_mul_of_nonneg_left (hb w) (abs_nonneg a)
      _ = |a| * C + |a| * C * ‖w‖ := by ring
  have hG : Continuous (fun w ↦ Real.exp (a * F w)) :=
    Real.continuous_exp.comp (continuous_const.mul hcont)
  have hbG : ∀ w, |Real.exp (a * F w)| ≤ Real.exp (|a| * C) * Real.exp (|a| * C * ‖w‖) := by
    intro w
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.2
    exact (le_abs_self _).trans (hsand w)
  have hlowG : ∀ w, Real.exp (-(|a| * C)) * Real.exp (-(|a| * C) * ‖w‖) ≤ Real.exp (a * F w) := by
    intro w
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := neg_abs_le (a * F w)
    have := hsand w
    linarith
  have hEpos : 0 < Real.exp (|a| * C) := Real.exp_pos _
  have hDpos : 0 < Real.exp (-(|a| * C)) := Real.exp_pos _
  set G : (V → ℝ) → ℝ := fun w ↦ Real.exp (a * F w) with hGdef
  have hIcont : Continuous (fun y : V → ℝ ↦ SpinGlass.gridHeat ρ G y) :=
    continuous_heat hG hEpos.le hκ0 (fun w ↦ hbG w) ρ
  have hlowI : ∀ y : V → ℝ, Real.exp (-(|a| * C)) * Real.exp (-(|a| * C) * ‖y‖) *
      gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ) ≤ SpinGlass.gridHeat ρ G y := by
    intro y
    have := heat_lower (V := V) (G := G) hEpos.le hκ0 (fun w ↦ hbG w) hG hDpos.le
      (fun w ↦ hlowG w) ρ y
    exact this
  have hupI : ∀ y : V → ℝ, SpinGlass.gridHeat ρ G y ≤
      Real.exp (|a| * C) * Real.exp (|a| * C * ‖y‖) *
        gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ) :=
    fun y ↦ ((le_abs_self _).trans (heat_upper hEpos.le hκ0 (fun w ↦ hbG w) ρ y))
  have hKlow := gaussExpMoment_pos (V := V) (-(|a| * C) * Real.sqrt ρ)
  have hKup := gaussExpMoment_pos (V := V) (|a| * C * Real.sqrt ρ)
  have hIpos : ∀ y : V → ℝ, 0 < SpinGlass.gridHeat ρ G y := fun y ↦
    lt_of_lt_of_le (by positivity) (hlowI y)
  set M0 : ℝ := |Real.log (Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ))| +
    |Real.log (Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ))| with hM0
  have hM0nn : 0 ≤ M0 := by positivity
  refine ⟨continuous_const.mul (Continuous.log hIcont (fun y ↦ (hIpos y).ne')),
    |a⁻¹| * (|a| * C + M0), by positivity, fun y ↦ ?_⟩

  have hlogup : Real.log (SpinGlass.gridHeat ρ G y) ≤
      Real.log (Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ)) +
        |a| * C * ‖y‖ := by
    have h1 := Real.log_le_log (hIpos y) (hupI y)
    have hpos1 : Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ) ≠ 0 := by
      exact (mul_pos hEpos hKup).ne'
    rw [show Real.exp (|a| * C) * Real.exp (|a| * C * ‖y‖) *
        gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ) =
        (Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ)) *
          Real.exp (|a| * C * ‖y‖) by ring] at h1
    rwa [Real.log_mul hpos1 (Real.exp_pos _).ne', Real.log_exp] at h1
  have hloglow : Real.log (Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ)) -
      |a| * C * ‖y‖ ≤ Real.log (SpinGlass.gridHeat ρ G y) := by
    have hx : 0 < Real.exp (-(|a| * C)) * Real.exp (-(|a| * C) * ‖y‖) *
        gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ) :=
      mul_pos (mul_pos hDpos (Real.exp_pos _)) hKlow
    have h1 := Real.log_le_log hx (hlowI y)
    have hpos1 : Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ) ≠ 0 :=
      (mul_pos hDpos hKlow).ne'
    rw [show Real.exp (-(|a| * C)) * Real.exp (-(|a| * C) * ‖y‖) *
        gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ) =
        (Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ)) *
          Real.exp (-(|a| * C) * ‖y‖) by ring, Real.log_mul hpos1 (Real.exp_pos _).ne',
      Real.log_exp] at h1
    have : -(|a| * C) * ‖y‖ = -(|a| * C * ‖y‖) := by ring
    linarith
  have hlogabs : |Real.log (SpinGlass.gridHeat ρ G y)| ≤ |a| * C * ‖y‖ + M0 := by
    rw [abs_le]
    have e1 := le_abs_self (Real.log (Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ)))
    have e2 := neg_abs_le (Real.log (Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ)))
    have e3 := abs_nonneg (Real.log (Real.exp (-(|a| * C)) * gaussExpMoment (V := V) (-(|a| * C) * Real.sqrt ρ)))
    have e4 := abs_nonneg (Real.log (Real.exp (|a| * C) * gaussExpMoment (V := V) (|a| * C * Real.sqrt ρ)))
    constructor
    · linarith
    · linarith
  have hn : 0 ≤ ‖y‖ := norm_nonneg y
  calc |a⁻¹ * Real.log (SpinGlass.gridHeat ρ G y)|
      = |a⁻¹| * |Real.log (SpinGlass.gridHeat ρ G y)| := by rw [abs_mul]
    _ ≤ |a⁻¹| * (|a| * C * ‖y‖ + M0) := mul_le_mul_of_nonneg_left hlogabs (abs_nonneg _)
    _ ≤ |a⁻¹| * ((|a| * C + M0) * (1 + ‖y‖)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith [mul_nonneg hM0nn hn, mul_nonneg hκ0 hn]
    _ = |a⁻¹| * (|a| * C + M0) * (1 + ‖y‖) := by ring

theorem exp_linBound_upper {F : (V → ℝ) → ℝ} (hF : LinBound F) (a d : ℝ) :
    ∃ E κ : ℝ, 0 ≤ E ∧ 0 ≤ κ ∧ ∀ w : V → ℝ, |Real.exp (a * (F w - d))| ≤ E * Real.exp (κ * ‖w‖) := by
  obtain ⟨_, C, hC, hb⟩ := hF
  refine ⟨Real.exp (|a| * (C + |d|)), |a| * C, (Real.exp_pos _).le, mul_nonneg (abs_nonneg _) hC,
    fun w ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hFd : |F w - d| ≤ C * (1 + ‖w‖) + |d| := by
    have h1 := abs_sub (F w) d
    have h2 := hb w
    linarith
  calc a * (F w - d) ≤ |a * (F w - d)| := le_abs_self _
    _ = |a| * |F w - d| := abs_mul _ _
    _ ≤ |a| * (C * (1 + ‖w‖) + |d|) := mul_le_mul_of_nonneg_left hFd (abs_nonneg _)
    _ = |a| * (C + |d|) + |a| * C * ‖w‖ := by ring

end Recursion

section Partition

variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem abs_spin (σ : Config V) (x : V) : |SpinGlass.spin σ x| = 1 := by
  unfold SpinGlass.spin
  split_ifs <;> norm_num

theorem finiteExponent_abs_le (b : Bond V → ℝ) (y : V → ℝ) (σ : Config V) :
    |SpinGlass.finiteExponent (Sum.elim b y) σ| ≤
      (∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖ := by
  unfold SpinGlass.finiteExponent
  simp only [SpinGlass.fieldValue, Sum.elim_inl, Sum.elim_inr]
  have h1 : |∑ e : Bond V, b e * SpinGlass.spin σ e.val.out.1 * SpinGlass.spin σ e.val.out.2|
      ≤ ∑ e : Bond V, |b e| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_spin, abs_spin, mul_one, mul_one]
  have h2 : |∑ x : V, y x * SpinGlass.spin σ x| ≤ (Fintype.card V : ℝ) * ‖y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hx : ∀ x : V, |y x * SpinGlass.spin σ x| ≤ ‖y‖ := fun x ↦ by
      rw [abs_mul, abs_spin, mul_one]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm y x
    calc ∑ x : V, |y x * SpinGlass.spin σ x| ≤ ∑ _x : V, ‖y‖ :=
          Finset.sum_le_sum fun x _ ↦ hx x
      _ = (Fintype.card V : ℝ) * ‖y‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem finitePartition_bounds (b : Bond V → ℝ) (y : V → ℝ) :
    Real.exp (-((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖)) ≤
        SpinGlass.finitePartition (Sum.elim b y) ∧
      SpinGlass.finitePartition (Sum.elim b y) ≤
        ((Finset.univ : Finset (Config V)).card : ℝ) *
          Real.exp ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) := by
  unfold SpinGlass.finitePartition
  constructor
  · have hsing := Finset.single_le_sum (f := fun σ : Config V ↦
        Real.exp (SpinGlass.finiteExponent (Sum.elim b y) σ))
      (fun σ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ : V ↦ true))
    refine le_trans (Real.exp_le_exp.2 ?_) hsing
    have h1 := finiteExponent_abs_le b y (fun _ : V ↦ true)
    have h2 := neg_abs_le (SpinGlass.finiteExponent (Sum.elim b y) (fun _ : V ↦ true))
    linarith
  · calc ∑ σ : Config V, Real.exp (SpinGlass.finiteExponent (Sum.elim b y) σ)
        ≤ ∑ _σ : Config V, Real.exp ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) := by
          refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.2 ?_
          exact (le_abs_self _).trans (finiteExponent_abs_le b y σ)
      _ = ((Finset.univ : Finset (Config V)).card : ℝ) *
          Real.exp ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem finitePartition_continuous (b : Bond V → ℝ) :
    Continuous (fun y : V → ℝ ↦ SpinGlass.finitePartition (Sum.elim b y)) := by
  unfold SpinGlass.finitePartition SpinGlass.finiteExponent
  simp only [SpinGlass.fieldValue, Sum.elim_inl, Sum.elim_inr]
  fun_prop

theorem partition_linBound (b : Bond V → ℝ) :
    LinBound (fun y : V → ℝ ↦ Real.log (SpinGlass.finitePartition (Sum.elim b y))) := by
  refine ⟨(finitePartition_continuous b).log (fun y ↦ (SpinGlass.finitePartition_pos _).ne'), ?_⟩
  have hB0 : 0 ≤ ∑ e : Bond V, |b e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
  have hN1 : (1 : ℝ) ≤ ((Finset.univ : Finset (Config V)).card : ℝ) := by
    have : 0 < (Finset.univ : Finset (Config V)).card := Finset.card_pos.2 Finset.univ_nonempty
    exact_mod_cast this
  have hlogN : 0 ≤ Real.log ((Finset.univ : Finset (Config V)).card : ℝ) := Real.log_nonneg hN1
  have hnorm0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  refine ⟨(∑ e : Bond V, |b e|) + Real.log ((Finset.univ : Finset (Config V)).card : ℝ) +
    (Fintype.card V : ℝ), by positivity, fun y ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := finitePartition_bounds b y
  have hT0 : 0 ≤ (∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖ :=
    add_nonneg hB0 (mul_nonneg hnorm0 (norm_nonneg y))
  have hZpos := SpinGlass.finitePartition_pos (Sum.elim b y)
  have hNpos : 0 < ((Finset.univ : Finset (Config V)).card : ℝ) := by linarith
  have hlog_lo : -((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) ≤
      Real.log (SpinGlass.finitePartition (Sum.elim b y)) := by
    have := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at this
  have hlog_hi : Real.log (SpinGlass.finitePartition (Sum.elim b y)) ≤
      Real.log ((Finset.univ : Finset (Config V)).card : ℝ) +
        ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) := by
    have := Real.log_le_log hZpos hhi
    rwa [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have habs : |Real.log (SpinGlass.finitePartition (Sum.elim b y))| ≤
      Real.log ((Finset.univ : Finset (Config V)).card : ℝ) +
        ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) := by
    rw [abs_le]
    constructor <;> linarith
  have hn := norm_nonneg y
  have hfinal : Real.log ((Finset.univ : Finset (Config V)).card : ℝ) +
      ((∑ e : Bond V, |b e|) + (Fintype.card V : ℝ) * ‖y‖) ≤
      ((∑ e : Bond V, |b e|) + Real.log ((Finset.univ : Finset (Config V)).card : ℝ) +
        (Fintype.card V : ℝ)) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (add_nonneg hB0 hlogN) hn, mul_nonneg hnorm0 hn]
  exact habs.trans hfinal

end Partition

section Finite

variable {V : Type} [Fintype V]

theorem finiteGridValue_linBound (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) :
    ∀ L : List ℝ, LinBound (fun y : V → ℝ ↦ SpinGlass.finiteGridValue b c ν L y) := by
  intro L
  induction L with
  | nil => exact partition_linBound b
  | cons q L ih =>
    cases L with
    | nil => exact partition_linBound b
    | cons r rest =>
      by_cases ha : 0 < SpinGlass.cumulative ν q
      · have hfun : (fun y : V → ℝ ↦ SpinGlass.finiteGridValue b c ν (q :: r :: rest) y) =
            fun y ↦ (SpinGlass.cumulative ν q)⁻¹ * Real.log (SpinGlass.gridHeat (c * (r - q))
              (fun w ↦ Real.exp (SpinGlass.cumulative ν q *
                SpinGlass.finiteGridValue b c ν (r :: rest) w)) y) := by
          funext y
          simp only [SpinGlass.finiteGridValue, ha, ↓reduceIte]
        rw [hfun]
        exact heat_exp_log_linBound ih ha _
      · have hfun : (fun y : V → ℝ ↦ SpinGlass.finiteGridValue b c ν (q :: r :: rest) y) =
            fun y ↦ SpinGlass.gridHeat (c * (r - q))
              (fun w ↦ SpinGlass.finiteGridValue b c ν (r :: rest) w) y := by
          funext y
          simp only [SpinGlass.finiteGridValue, ha, ↓reduceIte]
        rw [hfun]
        exact heat_linBound ih _

end Finite

end

end SpinGlass.W.GK051
