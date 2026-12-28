-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.WIT

open Filter Set
open scoped Topology

private theorem eval_dirac (hData : DiracMixtureGridData) (hEval : RightTrialEvaluation)
    {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ) {Φ : OrderParameter → ℝ}
    (hΦ : IsParisiFunctional t γ Φ) (q : Icc (0 : ℝ) 1) :
    Φ (orderDirac q) = diracTrial t γ q := by
  have h := hEval hData t γ ht hγ Φ hΦ q q le_rfl 0 (by simp)
  rw [(hData q q).1] at h
  rw [h, rightTrial, diracTrial, sub_self, mul_zero, Real.toNNReal_zero,
    scalarGaussianTilt_zeroVariance]
  ring

private theorem directional_nonneg {f : ℝ → ℝ} {u a r : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn f (Icc (0 : ℝ) 1) u) (hd : HasDerivWithinAt f a (Icc 0 1) u) :
    0 ≤ (r - u) * a := by
  have hdir := sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset hu hr)
  simpa [smul_eq_mul] using hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hdir

private theorem dirac_fixed_point (hData : DiracMixtureGridData) (hEval : RightTrialEvaluation)
    (hSlope : DiracTrialDerivative) (hBounds : TanhSquareAverageBounds)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) {Φ : OrderParameter → ℝ}
    (hΦ : IsParisiFunctional t γ Φ) (q : Icc (0 : ℝ) 1)
    (hmin : IsParisiMinimizer Φ (orderDirac q)) :
    (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (q : ℝ) = tanhSquareAverage (γ + t * (q : ℝ)) := by
  have hmin' : IsMinOn (diracTrial t γ) (Icc (0 : ℝ) 1) (q : ℝ) := by
    intro r hr
    have h := hmin (orderDirac ⟨r, hr⟩)
    rw [eval_dirac hData hEval ht.le hγ.le hΦ q,
      eval_dirac hData hEval ht.le hγ.le hΦ ⟨r, hr⟩] at h
    exact h
  have hd := hSlope t γ ht hγ q q.property
  let m := tanhSquareAverage (γ + t * (q : ℝ))
  have hm : 0 < m ∧ m < 1 := hBounds _ (by nlinarith [mul_nonneg ht.le q.property.1])
  have ht₂ : 0 < t / 2 := by positivity
  have hleft := directional_nonneg q.property (r := 0) (by simp) hmin' hd.hasDerivWithinAt
  have hright := directional_nonneg q.property (r := 1) (by simp) hmin' hd.hasDerivWithinAt
  change 0 ≤ (0 - (q : ℝ)) * (t / 2 * ((q : ℝ) - m)) at hleft
  change 0 ≤ (1 - (q : ℝ)) * (t / 2 * ((q : ℝ) - m)) at hright
  have hq₀ : 0 < (q : ℝ) := by
    rcases eq_or_lt_of_le q.property.1 with h | h
    · rw [← h, sub_zero, one_mul] at hright
      exact ((mul_neg_of_pos_of_neg ht₂ (sub_neg.mpr hm.1)).not_ge hright).elim
    · exact h
  have hq₁ : (q : ℝ) < 1 := by
    rcases eq_or_lt_of_le q.property.2 with h | h
    · rw [h] at hleft
      have hneg := mul_neg_of_neg_of_pos (by norm_num : (0 : ℝ) - 1 < 0)
        (mul_pos ht₂ (sub_pos.mpr hm.2))
      exact (hneg.not_ge hleft).elim
    · exact h
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hq₀, hq₁⟩
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 (q : ℝ) :=
    mem_of_superset (isOpen_Ioo.mem_nhds hq) Ioo_subset_Icc_self
  have hz := (hmin'.isLocalMin hnhds).hasDerivAt_eq_zero hd
  exact ⟨hq, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht₂.ne')⟩

private theorem second_derivative_nonneg {f g : ℝ → ℝ} {D a : ℝ}
    (hD : 0 < D) (hmin : ∀ x ∈ Ioo (0 : ℝ) D, f 0 ≤ f x)
    (hf : ∀ x : ℝ, 0 ≤ x → HasDerivWithinAt f (g x) (Ici 0) x)
    (hg₀ : g 0 = 0) (hg : HasDerivWithinAt g a (Ici 0) 0) : 0 ≤ a := by
  by_contra! ha
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    (hg.mono Ioi_subset_Ici_self)
  have hneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x < 0 := by
    filter_upwards [hslope.eventually_lt_const ha, self_mem_nhdsWithin] with x hs hx
    have hdiv : g x / x < 0 := by simpa [slope_def_field, hg₀] using hs
    simpa using (div_lt_iff₀ hx).mp hdiv
  obtain ⟨e, he, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  let b := min D e / 2
  have hb : 0 < b := half_pos (lt_min hD he)
  have hbD : b < D := (half_lt_self (lt_min hD he)).trans_le (min_le_left _ _)
  have hbe : b < e := (half_lt_self (lt_min hD he)).trans_le (min_le_right _ _)
  have hc : ContinuousOn f (Icc 0 b) :=
    fun x hx => (hf x hx.1).continuousWithinAt.mono (fun _ hy => hy.1)
  have hsub : interior (Icc 0 b) ⊆ Ici 0 := fun _ hx => (interior_subset hx).1
  have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 b) hc
    (fun x hx => (hf x (hsub hx)).mono hsub) (fun x hx => by
      rw [interior_Icc] at hx
      exact hsmall ⟨hx.1, hx.2.trans hbe⟩)
  exact (hanti ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb).not_ge (hmin b ⟨hb, hbD⟩)

private theorem necessary_stability (hData : DiracMixtureGridData) (hEval : RightTrialEvaluation)
    (hSlope : DiracTrialDerivative) (hBounds : TanhSquareAverageBounds)
    (hTilt : TiltOneMassDerivative) (hMass : RightTrialMassDerivative)
    (hShifts : CoshHeatShifts) (hHeat : DriftedHeatDerivative)
    (hGenerator : AveragedDoobHeatDerivative) (hCell : RightCellDerivatives)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) {Φ : OrderParameter → ℝ}
    (hΦ : IsParisiFunctional t γ Φ) : NecessaryPointMassStability t γ Φ := by
  intro q hmin
  obtain ⟨hq, hfix⟩ := dirac_fixed_point hData hEval hSlope hBounds ht hγ hΦ q hmin
  let v := γ + t * (q : ℝ)
  let f (d : ℝ) := (q : ℝ) * d / 2 + d ^ 2 / (4 * t) - rightTiltResponse v d
  let g (d : ℝ) := (q : ℝ) / 2 + d / (2 * t) - rightSecondMoment v d / 2
  have hv : 0 ≤ v := add_nonneg hγ.le (mul_nonneg ht.le q.property.1)
  have hCell' := hCell hShifts hHeat hGenerator v hv
  have hdoob₀ (A : ℝ → ℝ) : Paper.doobOperator 0 A = A := funext (Paper.doobOperator_zero A)
  have hf₀ : f 0 = 0 := by simp [f, rightTiltResponse, averagedDoob, hdoob₀]
  have hg₀ : g 0 = 0 := by
    have hmoment : rightSecondMoment v 0 = tanhSquareAverage v := by
      simp [rightSecondMoment, averagedDoob, tanhSquareAverage, hdoob₀]
    change (q : ℝ) = tanhSquareAverage v at hfix
    simp only [g, zero_div, add_zero, hmoment, ← hfix, sub_self]
  have hf (d : ℝ) (hd : 0 ≤ d) : HasDerivWithinAt f (g d) (Ici 0) d := by
    have hpol := (((hasDerivAt_id d).const_mul (q : ℝ)).div_const 2).add
      ((hasDerivAt_pow 2 d).div_const (4 * t))
    have h := hpol.hasDerivWithinAt.sub (hCell'.1 d hd)
    change HasDerivWithinAt f _ (Ici 0) d at h
    convert h using 1
    simp only [g, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [ht.ne']
    ring
  have hg : HasDerivWithinAt g (1 / (2 * t) - pointMassStabilityIntegral t γ q / 2) (Ici 0) 0 := by
    have hlin := ((hasDerivAt_id (0 : ℝ)).div_const (2 * t)).const_add ((q : ℝ) / 2)
    have hmoment : HasDerivWithinAt (rightSecondMoment v) (pointMassStabilityIntegral t γ q)
        (Ici 0) 0 := by
      simpa only [scalarGaussianHeat, zero_add, pointMassStabilityIntegral, v] using hCell'.2
    exact hlin.hasDerivWithinAt.sub (hmoment.div_const 2)
  have hD : 0 < t * (1 - (q : ℝ)) := mul_pos ht (sub_pos.mpr hq.2)
  have hmin' : ∀ d ∈ Ioo (0 : ℝ) (t * (1 - (q : ℝ))), f 0 ≤ f d := by
    intro d hd
    have hinc : 0 < d / t := div_pos hd.1 ht
    have hstep : d / t < 1 - (q : ℝ) := (div_lt_iff₀ ht).mpr (by simpa [mul_comm] using hd.2)
    let r : Icc (0 : ℝ) 1 := ⟨(q : ℝ) + d / t, add_nonneg q.property.1 hinc.le, by linarith⟩
    have hqr : (q : ℝ) < (r : ℝ) := lt_add_of_pos_right _ hinc
    have hz : (0 : ℝ) ∈ Icc 0 1 := by simp
    have hθ : IsMinOn (rightTrial t γ q r) (Icc (0 : ℝ) 1) 0 := by
      intro θ hθ
      change rightTrial t γ q r 0 ≤ rightTrial t γ q r θ
      rw [← hEval hData t γ ht.le hγ.le Φ hΦ q r hqr.le 0 hz,
        ← hEval hData t γ ht.le hγ.le Φ hΦ q r hqr.le θ hθ, (hData q r).1]
      exact hmin _
    have hnonneg := directional_nonneg hz (r := 1) (by simp) hθ (hMass hTilt t γ ht hγ.le q r hqr)
    have hd' : t * ((r : ℝ) - (q : ℝ)) = d := by
      change t * ((q : ℝ) + d / t - (q : ℝ)) = d
      rw [add_sub_cancel_left, mul_div_cancel₀ _ ht.ne']
    have hpenalty : t / 4 * ((r : ℝ) ^ 2 - (q : ℝ) ^ 2) = (q : ℝ) * d / 2 + d ^ 2 / (4 * t) := by
      dsimp [r]
      field_simp [ht.ne']
      ring
    rw [hf₀]
    simpa only [sub_zero, one_mul, hd', hpenalty, f, v] using hnonneg
  have hnonneg := second_derivative_nonneg hD hmin' hf hg₀ hg
  calc
    t * pointMassStabilityIntegral t γ q = (pointMassStabilityIntegral t γ q / 2) * (2 * t) := by ring
    _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * t)).mp (sub_nonneg.mp hnonneg)

private theorem uniform_instability (hSmall : GaussianSmallWindow) (hWindow : StabilityIntegralOnWindow) :
    ∃ t : ℝ, 0 < t ∧ ∀ q : Icc (0 : ℝ) 1, 1 < t * pointMassStabilityIntegral t 1 q := by
  let k := (Real.cosh (1 : ℝ))⁻¹ ^ 4
  let a := Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)
  let c := 2 * k * a
  have hk : 0 < k := pow_pos (inv_pos.mpr (Real.cosh_pos _)) _
  have ha : 0 < a := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hc : 0 < c := by dsimp [c]; positivity
  let s := 2 + 2 / c
  have hs : 1 < s := by dsimp [s]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]
  have hs₀ : 0 < s := zero_lt_one.trans hs
  let t := s ^ 2 - 1
  have ht : 0 < t := by dsimp [t]; nlinarith
  have hsqrt : Real.sqrt (1 + t) = s := by
    rw [show 1 + t = s ^ 2 by dsimp [t]; ring, Real.sqrt_sq hs₀.le]
  have hR : 1 / s ≤ 1 := (div_le_iff₀ hs₀).mpr (by linarith)
  refine ⟨t, ht, fun q => ?_⟩
  have h := hWindow t 1 ht.le zero_le_one (by positivity) q
  rw [hsqrt] at h
  have hlower : c / s ≤ pointMassStabilityIntegral t 1 q := calc
    c / s = k * (2 * (1 / s) * a) := by dsimp [c]; ring
    _ ≤ k * standardNormal.real (Icc (-(1 / s)) (1 / s)) :=
      mul_le_mul_of_nonneg_left (hSmall (1 / s) (one_div_pos.mpr hs₀) hR) hk.le
    _ ≤ pointMassStabilityIntegral t 1 q := h
  have hrat : t * (c / s) = c * (s - 1 / s) := by
    dsimp [t]
    field_simp [hs₀.ne']
  calc
    1 < c * (s - 1) := by
      have he : c * (s - 1) = c + 2 := by
        dsimp [s]
        field_simp [hc.ne']
        ring
      rw [he]
      linarith
    _ ≤ c * (s - 1 / s) := mul_le_mul_of_nonneg_left (sub_le_sub_left hR s) hc.le
    _ = t * (c / s) := hrat.symm
    _ ≤ t * pointMassStabilityIntegral t 1 q := mul_le_mul_of_nonneg_left hlower ht.le

theorem assembly (hData : DiracMixtureGridData) (hEval : RightTrialEvaluation)
    (hSlope : DiracTrialDerivative) (hBounds : TanhSquareAverageBounds)
    (hTilt : TiltOneMassDerivative) (hMass : RightTrialMassDerivative)
    (hShifts : CoshHeatShifts) (hHeat : DriftedHeatDerivative)
    (hGenerator : AveragedDoobHeatDerivative) (hCell : RightCellDerivatives)
    (hSmall : GaussianSmallWindow) (hWindow : StabilityIntegralOnWindow) : Target := by
  intro hgrid hstrict
  refine ⟨parisiPressure_of_grid hgrid hstrict, ?_⟩
  intro P μ hP
  have ht₂ : 0 < (2 : ℝ) := by norm_num
  obtain ⟨U, hU⟩ := hgrid 2 ht₂
  obtain ⟨Φ₀, hpair₀, _⟩ := hP 2 0 ht₂ le_rfl
  have hzero := zeroFieldMoment_of_grid (by norm_num : (1 : ℝ) < 2) hU
    ((hpair₀.1 Φ₀).mpr rfl) ((hpair₀.2 (μ 2 0)).mpr rfl)
  obtain ⟨t, ht, hlarge⟩ := uniform_instability hSmall hWindow
  obtain ⟨Φ₁, hpair₁, _⟩ := hP t 1 ht zero_le_one
  have hstable := necessary_stability hData hEval hSlope hBounds hTilt hMass hShifts hHeat
    hGenerator hCell ht zero_lt_one ((hpair₁.1 Φ₁).mpr rfl)
  exact ⟨⟨2, ht₂, hzero⟩, ⟨t, 1, ht, zero_lt_one,
    positiveFieldVariance_of_instability ((hpair₁.2 (μ t 1)).mpr rfl) hstable hlarge⟩⟩

end SpinGlass.BP.WIT
