-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridPenalty

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.WIT002

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open SpinGlass.BP.WIT SpinGlass.BP.GRID0

noncomputable section

private instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

theorem lipschitzWith_one_terminal : LipschitzWith 1 terminal :=
  lipschitzWith_one_log_two_cosh

theorem scalarGaussianAverage_zeroVariance (f : ℝ → ℝ) : scalarGaussianAverage 0 f = f := by
  funext x
  simp only [scalarGaussianAverage, gaussianReal_zero_var, integral_dirac, add_zero]

theorem scalarGaussianTilt_zeroMass (v : ℝ≥0) (f : ℝ → ℝ) :
    scalarGaussianTilt 0 v f = scalarGaussianAverage v f := by
  funext x
  simp [scalarGaussianTilt]

theorem lipschitzWith_one_scalarGaussianTilt {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (a : ℝ)
    (v : ℝ≥0) : LipschitzWith 1 (scalarGaussianTilt a v f) := by
  have heq : scalarGaussianTilt a v f = fun x : ℝ => if 0 < a then
      a⁻¹ * Real.log (∫ z, Real.exp (a * f (x + Real.sqrt (v : ℝ) * z)) ∂standardNormal)
      else ∫ z, f (x + Real.sqrt (v : ℝ) * z) ∂standardNormal := by
    funext x
    exact scalarGaussianTilt_eq_standardNormal a v hf.continuous.measurable x
  rw [heq]
  exact lipschitzWith_one_gaussianGridStep hf a (Real.sqrt (v : ℝ))

theorem lipschitzWith_one_scalarGaussianAverage {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (v : ℝ≥0) :
    LipschitzWith 1 (scalarGaussianAverage v f) := by
  rw [← scalarGaussianTilt_zeroMass]
  exact lipschitzWith_one_scalarGaussianTilt hf 0 v

theorem integrable_scalarGaussianAverage_shift {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (v : ℝ≥0)
    (x : ℝ) : Integrable (fun z => f (x + z)) (gaussianReal 0 v) :=
  (integrable_scalarGaussianShift_iff v hf.continuous.measurable x).2
    (integrable_gaussianShift_of_lipschitzWith_one hf (Real.sqrt (v : ℝ)) x)

theorem scalarGaussianAverage_add_const {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (c : ℝ) (v : ℝ≥0) :
    scalarGaussianAverage v (fun y => f y + c) = fun x => scalarGaussianAverage v f x + c := by
  funext x
  show ∫ z, (f (x + z) + c) ∂(gaussianReal 0 v) = ∫ z, f (x + z) ∂(gaussianReal 0 v) + c
  rw [integral_add (integrable_scalarGaussianAverage_shift hf v x) (integrable_const c)]
  simp [integral_const]

theorem scalarGaussianTilt_add_const {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {a : ℝ} (ha : 0 ≤ a)
    (c : ℝ) (v : ℝ≥0) :
    scalarGaussianTilt a v (fun y => f y + c) = fun x => scalarGaussianTilt a v f x + c := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    rw [scalarGaussianTilt_zeroMass, scalarGaussianTilt_zeroMass,
      scalarGaussianAverage_add_const hf c v]
  · have ha0 : a ≠ 0 := h0.ne'
    have hfM : Measurable f := hf.continuous.measurable
    have hfcM : Measurable (fun y => f y + c) := hfM.add_const c
    funext x
    rw [scalarGaussianTilt_eq_standardNormal a v hfcM x,
      scalarGaussianTilt_eq_standardNormal a v hfM x, ite_eq_left h0, ite_eq_left h0]
    have hI : Integrable (fun z => Real.exp (a * f (x + Real.sqrt (v : ℝ) * z))) standardNormal :=
      integrable_exp_gaussianShift_of_lipschitzWith_one hf a (Real.sqrt (v : ℝ)) x h0.le
    have hpos : 0 < ∫ z, Real.exp (a * f (x + Real.sqrt (v : ℝ) * z)) ∂standardNormal :=
      integral_exp_pos hI
    have hexp : ∀ z : ℝ, Real.exp (a * (f (x + Real.sqrt (v : ℝ) * z) + c)) =
        Real.exp (a * c) * Real.exp (a * f (x + Real.sqrt (v : ℝ) * z)) := by
      intro z
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hexp]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp,
      mul_add, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, add_comm]

theorem integral_average_eq_heat {T : ℝ → ℝ} (hT : LipschitzWith 1 T) {γ s : ℝ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ s) :
    ∫ z, scalarGaussianAverage (Real.toNNReal s) T (Real.sqrt γ * z) ∂standardNormal =
      scalarGaussianHeat T (γ + s) 0 := by
  have hρ : ((Real.toNNReal γ : ℝ≥0) : ℝ) = γ := Real.coe_toNNReal γ hγ
  have hw : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
  have hsum : ((Real.toNNReal γ + Real.toNNReal s : ℝ≥0) : ℝ) = γ + s := by
    rw [NNReal.coe_add, hρ, hw]
  have hAdd := scalarGaussianAverage_add (Real.toNNReal γ) (Real.toNNReal s) T 0
    (integrable_scalarGaussianAverage_shift hT (Real.toNNReal γ + Real.toNNReal s) 0)
  calc ∫ z, scalarGaussianAverage (Real.toNNReal s) T (Real.sqrt γ * z) ∂standardNormal
      = ∫ z, scalarGaussianAverage (Real.toNNReal s) T
          (0 + Real.sqrt ((Real.toNNReal γ : ℝ≥0) : ℝ) * z) ∂standardNormal := by
        simp only [hρ, zero_add]
    _ = scalarGaussianAverage (Real.toNNReal γ) (scalarGaussianAverage (Real.toNNReal s) T) 0 := by
        rw [scalarGaussianAverage_eq_standardNormal (Real.toNNReal γ)
          (lipschitzWith_one_scalarGaussianAverage hT (Real.toNNReal s)).continuous.measurable 0]
    _ = scalarGaussianAverage (Real.toNNReal γ + Real.toNNReal s) T 0 := hAdd
    _ = ∫ z, T (0 + Real.sqrt ((Real.toNNReal γ + Real.toNNReal s : ℝ≥0) : ℝ) * z)
          ∂standardNormal :=
        scalarGaussianAverage_eq_standardNormal _ hT.continuous.measurable 0
    _ = scalarGaussianHeat T (γ + s) 0 := by
        unfold scalarGaussianHeat
        rw [hsum]

theorem scalarGaussianTilt_one_terminal (v : ℝ≥0) (x : ℝ) :
    scalarGaussianTilt 1 v terminal x = terminal x + (v : ℝ) / 2 := by
  have hM : Measurable terminal := lipschitzWith_one_terminal.continuous.measurable
  rw [scalarGaussianTilt_eq_standardNormal 1 v hM x, ite_eq_left one_pos]
  have hexp : ∀ z : ℝ, Real.exp (1 * terminal (x + Real.sqrt (v : ℝ) * z)) =
      2 * Real.cosh (x + Real.sqrt (v : ℝ) * z) := by
    intro z
    rw [one_mul, terminal, Real.exp_log (by positivity)]
  simp only [hexp]
  have hcosh : ∫ z, Real.cosh (x + Real.sqrt (v : ℝ) * z) ∂standardNormal =
      Real.cosh x * Real.exp ((Real.sqrt (v : ℝ)) ^ 2 / 2) :=
    SKMB.SpinGlass.integral_cosh_add_mul_stdGaussian x (Real.sqrt (v : ℝ))
  rw [integral_const_mul, hcosh, Real.sq_sqrt (NNReal.coe_nonneg v), inv_one, one_mul, terminal,
    show 2 * (Real.cosh x * Real.exp ((v : ℝ) / 2)) = (2 * Real.cosh x) * Real.exp ((v : ℝ) / 2) by
      ring,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]

private theorem gridValue_cons_cons (t : ℝ) (η : OrderParameter) (q r : ℝ) (levels : List ℝ)
    (hStep : 0 ≤ t * (r - q)) :
    gridValue t η (q :: r :: levels) =
      scalarGaussianTilt (cumulative η q) (Real.toNNReal (t * (r - q)))
        (gridValue t η (r :: levels)) := by
  funext x
  rw [scalarGaussianTilt_eq_standardNormal _ _
    (lipschitzWith_one_gridValue t η (r :: levels)).continuous.measurable]
  simp only [gridValue, Real.coe_toNNReal _ hStep]

private theorem gridValue_dup_head (t : ℝ) (η : OrderParameter) (a : ℝ) (L : List ℝ) :
    gridValue t η (a :: a :: L) = gridValue t η (a :: L) := by
  rw [gridValue_cons_cons t η a a L (by simp)]
  simp only [sub_self, mul_zero, Real.toNNReal_zero, scalarGaussianTilt_zeroVariance]

private theorem gridValue_cons_congr (t : ℝ) (η : OrderParameter) (x r : ℝ) (L L' : List ℝ)
    (h : gridValue t η (r :: L) = gridValue t η (r :: L')) (hStep : 0 ≤ t * (r - x)) :
    gridValue t η (x :: r :: L) = gridValue t η (x :: r :: L') := by
  rw [gridValue_cons_cons t η x r L hStep, gridValue_cons_cons t η x r L' hStep, h]

private theorem exists_strict_grid (q r : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
    ∃ S : List ℝ, IsGrid S ∧ q ∈ S ∧ r ∈ S ∧
      ∀ (t : ℝ) (η : OrderParameter), 0 ≤ t → gridValue t η S = gridValue t η [0, q, r, 1] := by
  rcases hq.eq_or_lt with h0 | h0 <;> rcases hqr.eq_or_lt with h2 | h2 <;>
    rcases hr.eq_or_lt with h1 | h1
  · exfalso
    linarith
  · subst h0
    subst h2
    refine ⟨[0, 1], ⟨rfl, rfl, by norm_num⟩, by simp, by simp, fun t η _ => ?_⟩
    rw [gridValue_dup_head, gridValue_dup_head]
  · subst h0
    subst h1
    refine ⟨[0, 1], ⟨rfl, rfl, by norm_num⟩, by simp, by simp, fun t η ht => ?_⟩
    rw [gridValue_dup_head, gridValue_cons_congr t η 0 1 [1] [] (gridValue_dup_head t η 1 [])
      (mul_nonneg ht (by norm_num))]
  · subst h0
    refine ⟨[0, r, 1], ⟨rfl, rfl, by simp [h2, h1]⟩, by simp, by simp, fun t η _ => ?_⟩
    rw [gridValue_dup_head]
  · subst h2
    subst h1
    refine ⟨[0, 1], ⟨rfl, rfl, by norm_num⟩, by simp, by simp, fun t η ht => ?_⟩
    rw [gridValue_cons_congr t η 0 1 [1, 1] [1] (gridValue_dup_head t η 1 [1])
        (mul_nonneg ht (by linarith)),
      gridValue_cons_congr t η 0 1 [1] [] (gridValue_dup_head t η 1 []) (mul_nonneg ht (by linarith))]
  · subst h2
    refine ⟨[0, q, 1], ⟨rfl, rfl, by simp [h0, h1]⟩, by simp, by simp, fun t η ht => ?_⟩
    rw [gridValue_cons_congr t η 0 q [q, 1] [1] (gridValue_dup_head t η q [1])
      (mul_nonneg ht (by linarith))]
  · subst h1
    refine ⟨[0, q, 1], ⟨rfl, rfl, by simp [h0, h2]⟩, by simp, by simp, fun t η ht => ?_⟩
    have hq1 : 0 ≤ t * (1 - q) := mul_nonneg ht (by linarith)
    rw [gridValue_cons_congr t η 0 q [1, 1] [1]
      (gridValue_cons_congr t η q 1 [1] [] (gridValue_dup_head t η 1 []) hq1)
      (mul_nonneg ht (by linarith))]
  · refine ⟨[0, q, r, 1], ⟨rfl, rfl, by simp [h0, h2, h1]; exact ⟨by linarith, by linarith⟩⟩, by simp, by simp,
      fun t η _ => rfl⟩

private theorem gridValue_chain (t : ℝ) (η : OrderParameter) (q r θ : ℝ) (ht : 0 ≤ t)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hF : ∀ x : ℝ, cumulative η x =
      (1 - θ) * (if q ≤ x then 1 else 0) + θ * (if r ≤ x then 1 else 0)) :
    gridValue t η [0, q, r, 1] = fun x => scalarGaussianAverage (Real.toNNReal (t * q))
      (scalarGaussianTilt (1 - θ) (Real.toNNReal (t * (r - q))) terminal) x + t * (1 - r) / 2 := by
  have hTerm : gridValue t η [1] = terminal := by
    funext x
    rfl
  have hTop : gridValue t η [r, 1] = fun x => terminal x + t * (1 - r) / 2 := by
    have hStep : 0 ≤ t * (1 - r) := mul_nonneg ht (by linarith)
    have hc : cumulative η r = 1 := by
      rw [hF r, ite_eq_left hqr, ite_eq_left le_rfl]
      ring
    rw [gridValue_cons_cons t η r 1 [] hStep, hc, hTerm]
    funext x
    rw [scalarGaussianTilt_one_terminal, Real.coe_toNNReal _ hStep]
  have hMid : gridValue t η [q, r, 1] =
      fun x => scalarGaussianTilt (1 - θ) (Real.toNNReal (t * (r - q))) terminal x +
        t * (1 - r) / 2 := by
    have hStep : 0 ≤ t * (r - q) := mul_nonneg ht (sub_nonneg.2 hqr)
    have hcq : 0 ≤ cumulative η q := by
      rw [hF q]
      refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg hθ0 ?_)
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    rw [gridValue_cons_cons t η q r [1] hStep, hTop,
      scalarGaussianTilt_add_const lipschitzWith_one_terminal hcq (t * (1 - r) / 2)]
    by_cases hqr' : q = r
    · subst hqr'
      simp [scalarGaussianTilt_zeroVariance]
    · have hlt : q < r := lt_of_le_of_ne hqr hqr'
      have hcq' : cumulative η q = 1 - θ := by
        rw [hF q, ite_eq_left le_rfl, ite_eq_right (not_le.mpr hlt)]
        ring
      rw [hcq']
  have hLow : gridValue t η [0, q, r, 1] =
      fun x => scalarGaussianAverage (Real.toNNReal (t * q)) (gridValue t η [q, r, 1]) x := by
    rw [gridValue_cons_cons t η 0 q [r, 1] (mul_nonneg ht (by linarith))]
    rcases hq.eq_or_lt with h0 | h0
    · subst h0
      funext x
      simp [scalarGaussianTilt_zeroVariance, scalarGaussianAverage_zeroVariance]
    · have hc0 : cumulative η 0 = 0 := by
        rw [hF 0, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr (lt_of_lt_of_le h0 hqr))]
        ring
      rw [hc0, scalarGaussianTilt_zeroMass, sub_zero]
  rw [hLow, hMid,
    scalarGaussianAverage_add_const (lipschitzWith_one_scalarGaussianTilt lipschitzWith_one_terminal
      (1 - θ) (Real.toNNReal (t * (r - q)))) (t * (1 - r) / 2) (Real.toNNReal (t * q))]

private theorem integral_gridValue_chain (t : ℝ) (η : OrderParameter) (q r θ γ : ℝ) (ht : 0 ≤ t)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hF : ∀ x : ℝ, cumulative η x =
      (1 - θ) * (if q ≤ x then 1 else 0) + θ * (if r ≤ x then 1 else 0)) :
    ∫ z, gridValue t η [0, q, r, 1] (Real.sqrt γ * z) ∂standardNormal =
      scalarGaussianHeat (scalarGaussianTilt (1 - θ) (Real.toNNReal (t * (r - q))) terminal)
        (γ + t * q) 0 + t * (1 - r) / 2 := by
  rw [gridValue_chain t η q r θ ht hq hqr hr hθ0 hθ1 hF]
  have hT := lipschitzWith_one_scalarGaussianTilt lipschitzWith_one_terminal (1 - θ)
    (Real.toNNReal (t * (r - q)))
  have hA := lipschitzWith_one_scalarGaussianAverage hT (Real.toNNReal (t * q))
  have hI : Integrable (fun z => scalarGaussianAverage (Real.toNNReal (t * q))
      (scalarGaussianTilt (1 - θ) (Real.toNNReal (t * (r - q))) terminal) (Real.sqrt γ * z))
      standardNormal := by
    simpa using integrable_gaussianShift_of_lipschitzWith_one hA (Real.sqrt γ) 0
  simp only []
  rw [integral_add hI (integrable_const _), integral_const,
    integral_average_eq_heat hT hγ (mul_nonneg ht hq)]
  simp

theorem main : SpinGlass.BP.WIT.RightTrialEvaluation := by
  intro hData t γ ht hγ Φ hΦ q r hqr θ hθ
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2.1
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  obtain ⟨S, hS, hqS, hrS, hSeq⟩ := exists_strict_grid (q : ℝ) (r : ℝ) hq0 hqr hr1
  obtain ⟨hcum, hov, hgrid⟩ := (hData q r).2 θ hθ
  have hTrial := hgrid S hS hqS hrS
  have hPhi := hΦ.2 _ S hTrial
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  rw [hPhi]
  unfold gridFunctional
  rw [hSeq t _ ht, integral_gridValue_chain t _ (q : ℝ) (r : ℝ) θ γ ht hγ hq0 hqr hr1 hθ0 hθ1 hcum,
    integral_mul_cumulative, hov]
  unfold rightTrial
  ring

end

end SpinGlass.W.WIT002

end
