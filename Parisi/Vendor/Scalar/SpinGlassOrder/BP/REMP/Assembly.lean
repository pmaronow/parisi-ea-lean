-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT001.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT004.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT005.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT006.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT007.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT008.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT009.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT010.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT011.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT012.Main
public import Parisi.Vendor.Scalar.SKMB.Lemmas.AT.FixedPoint
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import all Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Assembly

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.REMP

open Filter Set
open scoped BigOperators Classical Topology

private theorem continuous_tanhSquareAverage : Continuous WIT.tanhSquareAverage := by
  have hparams : Continuous (fun v : ℝ => (((1 : ℝ), (0 : ℝ)), v)) :=
    continuous_const.prodMk continuous_id
  change Continuous (fun v : ℝ => WIT.tanhSquareAverage v)
  simpa only [Function.comp_def, SKMB.SpinGlass.AT.rsFixedPointRHS,
    SKMB.SpinGlass.AT.standardGaussianExpectation, WIT.tanhSquareAverage, scalarGaussianHeat,
    standardNormal, one_mul] using SKMB.SpinGlass.AT.continuous_rsFixedPointRHS.comp hparams

private theorem fixedPoint_le
    (hRatio : AntitoneOn (fun v : ℝ => WIT.tanhSquareAverage v / v) (Ioi 0))
    {t γ q r : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hq : 0 < q) (hr : 0 < r)
    (hqFix : q = WIT.tanhSquareAverage (γ + t * q))
    (hrFix : r = WIT.tanhSquareAverage (γ + t * r)) : q ≤ r := by
  by_contra! h
  have hqVariance : 0 < γ + t * q := by positivity
  have hrVariance : 0 < γ + t * r := by positivity
  have hle := hRatio (show γ + t * r ∈ Ioi 0 from hrVariance)
    (show γ + t * q ∈ Ioi 0 from hqVariance)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.le ht.le))
  change WIT.tanhSquareAverage (γ + t * q) / (γ + t * q) ≤
    WIT.tanhSquareAverage (γ + t * r) / (γ + t * r) at hle
  rw [← hqFix, ← hrFix] at hle
  apply hle.not_gt
  apply (div_lt_div_iff₀ hrVariance hqVariance).2
  nlinarith only [mul_pos hγ (sub_pos.mpr h)]

theorem replicaSymmetricFixedPoint (hPointwise : TanhDivArgumentAntitone)
    (hGaussian : TanhSquareAverageDivVarianceAntitone) : ReplicaSymmetricFixedPoint := by
  intro t γ ht hγ
  let f (q : ℝ) := WIT.tanhSquareAverage (γ + t * q)
  have hf : Continuous f :=
    continuous_tanhSquareAverage.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hBounds {q : ℝ} (hq : 0 ≤ q) : 0 < f q ∧ f q < 1 :=
    W.WIT004.main (γ + t * q) (by positivity)
  obtain ⟨q, hq, hFixed⟩ := exists_mem_Icc_isFixedPt hf.continuousOn zero_le_one
    (hBounds (le_refl (0 : ℝ))).1.le (hBounds zero_le_one).2.le
  have hqFix : q = f q := Eq.symm hFixed
  have hqInterior : q ∈ Ioo (0 : ℝ) 1 := hqFix ▸ hBounds hq.1
  refine ⟨q, ⟨hqInterior, hqFix⟩, fun r hr => ?_⟩
  have hRatio := hGaussian hPointwise
  exact le_antisymm
    (fixedPoint_le hRatio ht hγ hr.1.1 hqInterior.1 hr.2 hqFix)
    (fixedPoint_le hRatio ht hγ hqInterior.1 hr.1.1 hqFix hr.2)

private theorem necessaryStability {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    {Φ : OrderParameter → ℝ} (hΦ : IsParisiFunctional t γ Φ) :
    NecessaryPointMassStability t γ Φ :=
  WIT.necessary_stability W.WIT001.main W.WIT002.main W.WIT003.main W.WIT004.main
    W.WIT005.main W.WIT006.main W.WIT007.main W.WIT008.main W.WIT009.main W.WIT010.main
    ht hγ hΦ

theorem positiveFieldInstability (hRS : ReplicaSymmetricFixedPoint) :
    PositiveFieldInstability := by
  intro t γ ht hγ qRS hqRS hfixRS hUnstable Φ μ hPair
  have hΦ := (hPair.1 Φ).mpr rfl
  by_contra! hNonpos
  obtain ⟨q, rfl⟩ := (overlapVariance_eq_zero_iff μ).mp
    (le_antisymm hNonpos (overlapVariance_nonneg μ))
  have hMin := (hPair.2 (orderDirac q)).mpr rfl
  obtain ⟨hq, hfix⟩ := WIT.dirac_fixed_point W.WIT001.main W.WIT002.main
    W.WIT003.main W.WIT004.main ht hγ hΦ q hMin
  obtain ⟨_, _, hUnique⟩ := hRS t γ ht hγ
  have hqEq : (q : ℝ) = qRS := (hUnique q ⟨hq, hfix⟩).trans (hUnique qRS ⟨hqRS, hfixRS⟩).symm
  have hStable := necessaryStability ht hγ hΦ q hMin
  rw [hqEq] at hStable
  exact hUnstable.not_ge hStable

private theorem uniform_large_instability {γ : ℝ} (hγ : 0 < γ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ q : Icc (0 : ℝ) 1,
      1 < t * pointMassStabilityIntegral t γ q := by
  let k := (Real.cosh (1 : ℝ))⁻¹ ^ 4
  let a := Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)
  let c := 2 * k * a
  have hk : 0 < k := pow_pos (inv_pos.mpr (Real.cosh_pos _)) _
  have ha : 0 < a := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hc : 0 < c := by dsimp [c]; positivity
  let t₀ := γ + 1 + (2 / c) ^ 2
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  refine ⟨t₀, ht₀, fun t ht q => ?_⟩
  have htPos := ht₀.trans_le ht
  have hγt : γ ≤ t := by dsimp [t₀] at ht; linarith [sq_nonneg (2 / c)]
  have hVariance : 1 ≤ γ + t := by dsimp [t₀] at ht; linarith [sq_nonneg (2 / c)]
  have hVariancePos := zero_lt_one.trans_le hVariance
  let s := Real.sqrt (γ + t)
  have hs : 0 < s := Real.sqrt_pos.mpr hVariancePos
  have hsSq : s ^ 2 = γ + t := Real.sq_sqrt hVariancePos.le
  have hsOne : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hVariance
  have hSmall := W.WIT011.main (1 / s) (one_div_pos.mpr hs)
    ((div_le_iff₀ hs).2 (by simpa only [one_mul] using hsOne))
  have hlower : c / s ≤ pointMassStabilityIntegral t γ q := calc
    c / s = k * (2 * (1 / s) * a) := by dsimp [c]; ring
    _ ≤ k * MeasureTheory.Measure.real standardNormal (Icc (-(1 / s)) (1 / s)) :=
      mul_le_mul_of_nonneg_left hSmall hk.le
    _ ≤ pointMassStabilityIntegral t γ q := W.WIT012.main t γ htPos.le hγ.le hVariancePos q
  have hScale : 2 < c * s := by
    have hsq : (2 / c) ^ 2 < γ + t := by dsimp [t₀] at ht; linarith
    have harg : 2 / c < s := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg (2 / c)) hsq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 / c)] at h
    simpa only [mul_comm] using (div_lt_iff₀ hc).1 harg
  have hts : s ^ 2 ≤ 2 * t := by linarith only [hsSq, hγt]
  calc
    1 < t * (c / s) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hs).2
      nlinarith only [mul_lt_mul_of_pos_left hScale hs, mul_le_mul_of_nonneg_left hts hc.le]
    _ ≤ t * pointMassStabilityIntegral t γ q := mul_le_mul_of_nonneg_left hlower htPos.le

theorem largeBondVariance : LargeBondVariance := by
  intro γ hγ
  obtain ⟨t₀, ht₀, hLarge⟩ := uniform_large_instability hγ
  refine ⟨t₀, ht₀, fun t ht Φ μ hPair => ?_⟩
  exact positiveFieldVariance_of_instability ((hPair.2 μ).mpr rfl)
    (necessaryStability (ht₀.trans_le ht) hγ ((hPair.1 Φ).mpr rfl)) (hLarge t ht)

theorem zeroFieldDirac : ZeroFieldDirac := by
  intro t ht Φ μ hPair
  have hEval : ZeroFieldDiracEvaluation t Φ := by
    intro q
    simpa only [WIT.diracTrial, scalarGaussianHeat, WIT.terminal, zero_add, zeroFieldTrial] using
      WIT.eval_dirac W.WIT001.main W.WIT002.main ht.le le_rfl ((hPair.1 Φ).mpr rfl) q
  exact ⟨hEval, fun h => zeroFieldMoment_of_diracEvaluation h ((hPair.2 μ).mpr rfl) hEval⟩

private theorem size_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : 0 < (N : ℝ) - 1 := by
  have h := (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
  linarith

private theorem reciprocal_size_limit :
    Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem one_sub_reciprocal_size {N : ℕ} (hN : (N : ℝ) ≠ 0) :
    1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
  field_simp [hN]

private theorem unordered_covariance_formula (hPairs : UnorderedPairOverlapSum) (t : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (σ τ : Config (Fin N)) :
    unorderedSKCovariance t σ τ =
      t * ((N : ℝ) ^ 2 * windowOverlap Finset.univ σ τ ^ 2 - (N : ℝ)) /
        (2 * ((N : ℝ) - 1)) := by
  have hPos := size_sub_one_pos hN
  have hNonzero : (N : ℝ) ≠ 0 := by linarith
  let u (i : Fin N) := spin σ i * spin τ i
  have hspin (ρ : Config (Fin N)) (i : Fin N) : spin ρ i ^ 2 = 1 := by
    unfold spin
    split <;> norm_num
  have hu (i : Fin N) : u i ^ 2 = 1 := by simp [u, mul_pow, hspin]
  have hsum := hPairs N u hu
  have hOverlap : (N : ℝ) * windowOverlap Finset.univ σ τ = ∑ i : Fin N, u i := by
    simp only [windowOverlap, Finset.card_univ, Fintype.card_fin, u]
    field_simp [hNonzero]
  rw [← hOverlap, mul_pow] at hsum
  change t / ((N : ℝ) - 1) * (∑ e : Bond (Fin N), u e.val.out.1 * u e.val.out.2) = _
  rw [← hsum]
  field_simp

private theorem unordered_covariance (hPairs : UnorderedPairOverlapSum) :
    UnorderedSKCovariance := by
  intro t _
  refine ⟨fun N hN => unordered_covariance_formula hPairs t hN, ?_⟩
  intro σ τ q hQ
  let Q (N : ℕ) := windowOverlap Finset.univ (σ N) (τ N)
  have hNormalized : Tendsto (fun N : ℕ => (t / 2) * ((Q N ^ 2 - 1 / (N : ℝ)) /
      (1 - 1 / (N : ℝ)))) atTop (𝓝 (t * q ^ 2 / 2)) := by
    have h := (((hQ.pow 2).sub reciprocal_size_limit).div
      (reciprocal_size_limit.const_sub 1) (by norm_num)).const_mul (t / 2)
    simpa only [Pi.div_apply, Q, sub_zero, div_one, show t / 2 * q ^ 2 = t * q ^ 2 / 2 by ring]
      using h
  refine hNormalized.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hPos := size_sub_one_pos hN
  have hNonzero : (N : ℝ) ≠ 0 := by linarith
  rw [unordered_covariance_formula hPairs t hN, one_sub_reciprocal_size hNonzero]
  dsimp only [Q]
  field_simp

private theorem talagrand_convention : TalagrandConvention := by
  intro t ht
  constructor
  · intro N hN β hβ
    have hPos := size_sub_one_pos hN
    have hNonzero : (N : ℝ) ≠ 0 := by linarith
    have hVar : 0 ≤ t * (N : ℝ) / ((N : ℝ) - 1) := by positivity
    rw [div_eq_div_iff hNonzero hPos.ne', eq_comm (a := β),
      Real.sqrt_eq_iff_eq_sq hVar hβ, div_eq_iff hPos.ne']
    exact eq_comm
  · have hBase : Tendsto (fun N : ℕ => t / (1 - 1 / (N : ℝ))) atTop (𝓝 t) := by
      have h := ((reciprocal_size_limit.const_sub 1).inv₀ (by norm_num)).const_mul t
      simpa only [div_eq_mul_inv, sub_zero, inv_one, mul_one] using h
    have hVar : Tendsto (fun N : ℕ => t * (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 t) := by
      refine hBase.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hPos := size_sub_one_pos hN
      have hNonzero : (N : ℝ) ≠ 0 := by linarith
      rw [one_sub_reciprocal_size hNonzero]
      field_simp
    exact (Real.continuous_sqrt.tendsto t).comp hVar

private theorem panchenko_convention : PanchenkoConvention := by
  intro t γ β₂ β₁ _ _
  constructor
  · intro h
    have hPlus := h 1 (by norm_num)
    have hMinus := h (-1) (by norm_num)
    norm_num at hPlus hMinus
    exact ⟨by linarith only [hPlus, hMinus], by linarith only [hPlus, hMinus]⟩
  · rintro ⟨h₂, h₁⟩ q _
    rw [h₂, h₁]
    ring

theorem skConventions (hPairs : UnorderedPairOverlapSum) : SKConventions :=
  ⟨unordered_covariance hPairs, talagrand_convention, panchenko_convention⟩

theorem assembly (hPointwise : TanhDivArgumentAntitone)
    (hGaussian : TanhSquareAverageDivVarianceAntitone) (hPairs : UnorderedPairOverlapSum) :
    Target :=
  let hRS := replicaSymmetricFixedPoint hPointwise hGaussian
  ⟨hRS, positiveFieldInstability hRS, largeBondVariance, zeroFieldDirac, skConventions hPairs⟩

end SpinGlass.BP.REMP
