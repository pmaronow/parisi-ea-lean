-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.External
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

def orderDirac (q : Set.Icc (0 : ℝ) 1) : OrderParameter :=
  (Measure.dirac q).toProbabilityMeasure

private theorem measure_eq_dirac_of_ae {μ : OrderParameter} {q : Set.Icc (0 : ℝ) 1}
    (h : ∀ᵐ x ∂(μ : Measure _), x = q) : μ = orderDirac q := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure _) = Measure.dirac q
  have h' : (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) =ᵐ[(μ : Measure (Set.Icc (0 : ℝ) 1))]
      (fun _ => q) := h
  have heq : Measure.map id (μ : Measure (Set.Icc (0 : ℝ) 1)) =
      Measure.map (fun _ : Set.Icc (0 : ℝ) 1 => q) (μ : Measure (Set.Icc (0 : ℝ) 1)) :=
    Measure.map_congr h'
  rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at heq

private theorem momentIntegrable (μ : OrderParameter) (k : ℕ) :
    Integrable (fun q : Set.Icc (0 : ℝ) 1 => (q : ℝ) ^ k) (μ : Measure _) :=
  ((continuous_subtype_val : Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem overlapMoment_dirac (q : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    overlapMoment (orderDirac q) k = (q : ℝ) ^ k := by
  change (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ k ∂Measure.dirac q) = _
  exact integral_dirac _ _

theorem overlapMoment_two_eq_zero_iff (μ : OrderParameter) :
    overlapMoment μ 2 = 0 ↔ μ = orderDirac ⟨0, by simp⟩ := by
  constructor
  · intro hz
    have hae := (integral_eq_zero_iff_of_nonneg (fun q : Set.Icc (0 : ℝ) 1 => sq_nonneg (q : ℝ))
      (momentIntegrable μ 2)).mp hz
    apply measure_eq_dirac_of_ae
    filter_upwards [hae] with q hq
    apply Subtype.ext
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hq
  · intro h
    rw [h, overlapMoment_dirac]
    norm_num

private theorem mean_mem_unitInterval (μ : OrderParameter) :
    overlapMoment μ 1 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg fun q => pow_nonneg q.property.1 1
  · have h := integral_mono (momentIntegrable μ 1) (integrable_const (1 : ℝ))
      (fun q => by simpa only [pow_one] using q.property.2)
    simpa [overlapMoment] using h

private theorem overlapMemLp (μ : OrderParameter) :
    MemLp (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) 2 (μ : Measure _) :=
  memLp_of_bounded (Eventually.of_forall Subtype.property)
    continuous_subtype_val.aestronglyMeasurable 2

private theorem overlapVariance_eq_variance (μ : OrderParameter) :
    overlapVariance μ = variance (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (μ : Measure _) := by
  rw [variance_eq_sub (overlapMemLp μ)]
  simp only [overlapVariance, overlapMoment, Pi.pow_apply, pow_one]

theorem overlapVariance_nonneg (μ : OrderParameter) : 0 ≤ overlapVariance μ := by
  rw [overlapVariance_eq_variance]
  exact variance_nonneg _ _

theorem overlapVariance_eq_zero_iff (μ : OrderParameter) :
    overlapVariance μ = 0 ↔ ∃ q, μ = orderDirac q := by
  constructor
  · intro hz
    let q : Set.Icc (0 : ℝ) 1 := ⟨overlapMoment μ 1, mean_mem_unitInterval μ⟩
    rw [overlapVariance_eq_variance] at hz
    have hae := ae_eq_integral_of_variance_eq_zero (overlapMemLp μ) hz
    refine ⟨q, measure_eq_dirac_of_ae ?_⟩
    filter_upwards [hae] with x hx
    exact Subtype.ext (by simpa only [q, overlapMoment, pow_one] using hx)
  · rintro ⟨q, rfl⟩
    simp [overlapVariance, overlapMoment_dirac]

def zeroFieldTrial (t q : ℝ) : ℝ :=
  (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * q) * z)) ∂standardNormal) + t * (1 - q) ^ 2 / 4

def ZeroFieldDiracEvaluation (t : ℝ) (Φ : OrderParameter → ℝ) : Prop :=
  ∀ q : Set.Icc (0 : ℝ) 1, Φ (orderDirac q) = zeroFieldTrial t q

def ZeroFieldTrialUpperRemainder (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
    zeroFieldTrial t q - zeroFieldTrial t 0 ≤ t * (1 - t) * q ^ 2 / 4 + C * q ^ 3

private theorem expNegDeriv (x : ℝ) :
    HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg

private theorem tanhDeriv (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h₁ := Real.hasDerivAt_exp x
  have h₂ := expNegDeriv x
  have hne : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [show Real.tanh = (fun y => (Real.exp y - Real.exp (-y)) /
    (Real.exp y + Real.exp (-y))) from funext Real.tanh_eq]
  convert (h₁.fun_sub h₂).fun_div (h₁.fun_add h₂) hne using 1
  field_simp; ring

private theorem logCoshDeriv (x : ℝ) :
    HasDerivAt (fun y => Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  have h₁ := Real.hasDerivAt_exp x
  have h₂ := expNegDeriv x
  have hne : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [show (fun y => Real.log (2 * Real.cosh y)) = (fun y => Real.log (Real.exp y + Real.exp (-y))) by
    funext y
    rw [Real.cosh_eq]
    ring_nf]
  convert (h₁.fun_add h₂).log hne using 1
  simp [Real.tanh_eq, sub_eq_add_neg]

private theorem fromZero {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(hf y).deriv]
      exact h' y (interior_subset hy))
  exact hm le_rfl hx hx

private theorem tanh_nonneg_local {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

private theorem tanh_le_identity {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have h := fromZero (f := fun y => y - Real.tanh y) (f' := fun y => Real.tanh y ^ 2)
    (fun y => by convert (hasDerivAt_id y).sub (tanhDeriv y) using 1 <;> first | rfl | ring)
    (fun y _ => sq_nonneg _) hx
  simpa only [Real.tanh_zero, sub_zero, sub_nonneg] using h

private theorem identity_sub_tanh_le {x : ℝ} (hx : 0 ≤ x) : x - Real.tanh x ≤ x ^ 3 / 3 := by
  have h := fromZero (f := fun y => Real.tanh y - y + y ^ 3 / 3)
    (f' := fun y => y ^ 2 - Real.tanh y ^ 2)
    (fun y => by
      convert ((tanhDeriv y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 3)
        using 1 <;> first | rfl | ring)
    (fun y hy => sub_nonneg.mpr (pow_le_pow_left₀ (tanh_nonneg_local hy) (tanh_le_identity hy) 2)) hx
  simp at h
  linarith

private theorem tanh_cubic_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
  have h := fromZero (f := fun y => y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y)
    (f' := fun y => Real.tanh y ^ 2 - y ^ 2 + 2 * y ^ 4 / 3)
    (fun y => by
      convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
        (((hasDerivAt_pow 5 y).const_mul 2).div_const 15)).sub (tanhDeriv y) using 1 <;> first | rfl | ring)
    (fun y hy => by
      have hdiff := identity_sub_tanh_le hy
      have hsum : y + Real.tanh y ≤ 2 * y := by linarith [tanh_le_identity hy]
      have hmul := mul_le_mul hdiff hsum (add_nonneg hy (tanh_nonneg_local hy)) (by positivity)
      nlinarith) hx
  simp at h
  linarith

private theorem logCosh_upper_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2 * Real.cosh x) ≤ Real.log 2 + x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  have h := fromZero
    (f := fun y => Real.log 2 + y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45 - Real.log (2 * Real.cosh y))
    (f' := fun y => y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y)
    (fun y => by
      convert ((((hasDerivAt_pow 2 y).div_const 2).const_add (Real.log 2)).sub
        ((hasDerivAt_pow 4 y).div_const 12)).add ((hasDerivAt_pow 6 y).div_const 45) |>.sub
          (logCoshDeriv y) using 1; ring)
    (fun y hy => sub_nonneg.mpr (tanh_cubic_upper hy)) hx
  simpa [sub_nonneg] using h

theorem logCosh_trial_upper (x : ℝ) :
    Real.log (2 * Real.cosh x) ≤ Real.log 2 + x ^ 2 / 2 - x ^ 4 / 12 + x ^ 6 / 45 := by
  by_cases hx : 0 ≤ x
  · exact logCosh_upper_nonneg hx
  · have h := logCosh_upper_nonneg (x := -x) (by linarith)
    rw [Real.cosh_neg, show (-x) ^ 2 = x ^ 2 by ring,
      show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 6 = x ^ 6 by ring] at h
    exact h

private def standardMgf (x : ℝ) : ℝ := Real.exp (x ^ 2 / 2)

private theorem standardMgfDeriv (x : ℝ) : HasDerivAt standardMgf (x * standardMgf x) x := by
  unfold standardMgf
  convert ((hasDerivAt_pow 2 x).div_const 2).exp using 1
  ring

private theorem standardMgfWeighted (f : ℝ → ℝ) (x a : ℝ) (hf : HasDerivAt f a x) :
    HasDerivAt (fun y => f y * standardMgf y) ((a + x * f x) * standardMgf x) x := by
  convert hf.fun_mul (standardMgfDeriv x) using 1
  ring

private theorem standardMgf_pow_deriv :
    iteratedDeriv 2 standardMgf = (fun x => (1 + x ^ 2) * standardMgf x) ∧
    iteratedDeriv 4 standardMgf = (fun x => (3 + 6 * x ^ 2 + x ^ 4) * standardMgf x) := by
  have h₂ : iteratedDeriv 2 standardMgf = (fun x => (1 + x ^ 2) * standardMgf x) := by
    change iteratedDeriv (1 + 1) standardMgf = _
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      funext (fun x => (standardMgfDeriv x).deriv)]
    funext x
    convert (standardMgfWeighted id x 1 (hasDerivAt_id x)).deriv using 1 <;> first | rfl | simp [id_eq, pow_two]
  have h₃ : iteratedDeriv 3 standardMgf = (fun x => (3 * x + x ^ 3) * standardMgf x) := by
    change iteratedDeriv (2 + 1) standardMgf = _
    rw [iteratedDeriv_succ, h₂]
    funext x
    have hq : HasDerivAt (fun y => 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    convert (standardMgfWeighted _ x _ hq).deriv using 1
    ring
  have h₄ : iteratedDeriv 4 standardMgf = (fun x => (3 + 6 * x ^ 2 + x ^ 4) * standardMgf x) := by
    change iteratedDeriv (3 + 1) standardMgf = _
    rw [iteratedDeriv_succ, h₃]
    funext x
    have hq : HasDerivAt (fun y => 3 * y + y ^ 3) (3 + 3 * x ^ 2) x := by
      convert ((hasDerivAt_id x).const_mul 3).fun_add (hasDerivAt_pow 3 x) using 1 <;>
        first | rfl | norm_num
    convert (standardMgfWeighted _ x _ hq).deriv using 1
    ring
  exact ⟨h₂, h₄⟩

private theorem standardNormal_interior :
    0 ∈ interior (integrableExpSet (fun x : ℝ => x) standardNormal) := by
  simp [standardNormal, integrableExpSet_fun_id_gaussianReal]

private theorem standardNormal_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) standardNormal :=
  integrable_pow_of_mem_interior_integrableExpSet standardNormal_interior n

private theorem standardNormal_evenMoments :
    (∫ z : ℝ, z ^ 2 ∂standardNormal) = 1 ∧ (∫ z : ℝ, z ^ 4 ∂standardNormal) = 3 := by
  have h : mgf (fun x : ℝ => x) standardNormal = standardMgf := by
    unfold standardMgf
    simp [standardNormal, mgf_fun_id_gaussianReal]
  constructor
  · change (∫ z, ((fun x : ℝ => x) ^ 2) z ∂standardNormal) = 1
    rw [← iteratedDeriv_mgf_zero standardNormal_interior 2, h, standardMgf_pow_deriv.1]
    norm_num [standardMgf]
  · change (∫ z, ((fun x : ℝ => x) ^ 4) z ∂standardNormal) = 3
    rw [← iteratedDeriv_mgf_zero standardNormal_interior 4, h, standardMgf_pow_deriv.2]
    norm_num [standardMgf]

private instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem standard_logCosh_integrable (s : ℝ) :
    Integrable (fun z => Real.log (2 * Real.cosh (s * z))) standardNormal := by
  have hi (n : ℕ) : Integrable (fun z : ℝ => (s * z) ^ n) standardNormal := by
    simpa only [mul_pow] using (standardNormal_integrable_pow n).const_mul (s ^ n)
  have hpoly : Integrable (fun z =>
      Real.log 2 + (s * z) ^ 2 / 2 - (s * z) ^ 4 / 12 + (s * z) ^ 6 / 45) standardNormal :=
    (((integrable_const _).add ((hi 2).div_const 2)).sub ((hi 4).div_const 12)).add ((hi 6).div_const 45)
  have hc : Continuous (fun z => Real.log (2 * Real.cosh (s * z))) := by
    apply Continuous.log (by fun_prop)
    intro z
    have hz := Real.cosh_pos (s * z)
    positivity
  apply hpoly.mono' hc.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.log_nonneg (by nlinarith [Real.one_le_cosh (s * z)]))]
  exact logCosh_trial_upper (s * z)

theorem zeroFieldTrial_upperRemainder {t : ℝ} (ht : 0 ≤ t) : ZeroFieldTrialUpperRemainder t := by
  let C := t ^ 3 * (∫ z : ℝ, z ^ 6 ∂standardNormal) / 45
  refine ⟨C, div_nonneg (mul_nonneg (pow_nonneg ht _) (integral_nonneg (fun z => by positivity)))
    (by norm_num), ?_⟩
  intro q hq
  let s := Real.sqrt (t * q)
  let f := fun z => Real.log (2 * Real.cosh (s * z))
  let p := fun z => Real.log 2 + (s * z) ^ 2 / 2 - (s * z) ^ 4 / 12 + (s * z) ^ 6 / 45
  have hi (n : ℕ) : Integrable (fun z : ℝ => (s * z) ^ n) standardNormal := by
    simpa only [mul_pow] using (standardNormal_integrable_pow n).const_mul (s ^ n)
  have hconst : Integrable (fun _ : ℝ => Real.log 2) standardNormal := integrable_const _
  have hpoly : Integrable p standardNormal :=
    ((hconst.add ((hi 2).div_const 2)).sub ((hi 4).div_const 12)).add ((hi 6).div_const 45)
  have hF : Integrable f standardNormal := standard_logCosh_integrable s
  have hbound : ∫ z, f z ∂standardNormal ≤ ∫ z, p z ∂standardNormal :=
    integral_mono hF hpoly fun z => logCosh_trial_upper (s * z)
  have hpow_integral (n : ℕ) : (∫ z : ℝ, (s * z) ^ n ∂standardNormal) =
      s ^ n * ∫ z : ℝ, z ^ n ∂standardNormal := by
    simp only [mul_pow, integral_const_mul]
  have hpoly_integral : (∫ z, p z ∂standardNormal) =
      Real.log 2 + s ^ 2 / 2 - s ^ 4 * 3 / 12 + s ^ 6 * (∫ z : ℝ, z ^ 6 ∂standardNormal) / 45 := by
    have h₁ := integral_add hconst ((hi 2).div_const 2)
    have h₂ := integral_sub (hconst.add ((hi 2).div_const 2)) ((hi 4).div_const 12)
    have h₃ := integral_add ((hconst.add ((hi 2).div_const 2)).sub ((hi 4).div_const 12))
      ((hi 6).div_const 45)
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃
    rw [show p = _ from rfl, h₃, h₂, h₁]
    simp [integral_div, hpow_integral, standardNormal_evenMoments.1, standardNormal_evenMoments.2]
  have hs₂ : s ^ 2 = t * q := Real.sq_sqrt (mul_nonneg ht hq.1)
  have hs₄ : s ^ 4 = (t * q) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs₂]
  have hs₆ : s ^ 6 = (t * q) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hs₂]
  rw [hpoly_integral, hs₂, hs₄, hs₆] at hbound
  have hz : zeroFieldTrial t 0 = Real.log 2 + t / 4 := by simp [zeroFieldTrial, standardNormal]
  rw [hz]
  change (∫ z, f z ∂standardNormal) + t * (1 - q) ^ 2 / 4 - (Real.log 2 + t / 4) ≤ _
  calc
    _ ≤ (Real.log 2 + (t * q) / 2 - (t * q) ^ 2 * 3 / 12 +
        (t * q) ^ 3 * (∫ z : ℝ, z ^ 6 ∂standardNormal) / 45) +
        t * (1 - q) ^ 2 / 4 - (Real.log 2 + t / 4) := by linarith only [hbound]
    _ = _ := by dsimp [C]; ring

theorem zeroFieldTrial_improves {t : ℝ} (ht : 1 < t) (hR : ZeroFieldTrialUpperRemainder t) :
    ∃ q : Set.Icc (0 : ℝ) 1, 0 < (q : ℝ) ∧ zeroFieldTrial t q < zeroFieldTrial t 0 := by
  obtain ⟨C, hC, hR⟩ := hR
  let a := t * (t - 1) / 4
  have ha : 0 < a := div_pos (mul_pos (by linarith) (sub_pos.mpr ht)) (by norm_num)
  have hden : 0 < 2 * (C + 1) := by positivity
  let q := min (1 / 2 : ℝ) (a / (2 * (C + 1)))
  have hq : 0 < q := lt_min (by norm_num) (div_pos ha hden)
  have hq₁ : q ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hqa : q * (2 * (C + 1)) ≤ a := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hCq : C * q ≤ a / 2 := by linarith [show q * (2 * (C + 1)) = 2 * (C * q) + 2 * q by ring]
  have hmul := mul_le_mul_of_nonneg_right hCq (sq_nonneg q)
  have hneg : -a / 2 * q ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have hcoeff : t * (1 - t) / 4 = -a := by dsimp [a]; ring
  refine ⟨⟨q, hq.le, hq₁⟩, hq, sub_lt_zero.mp ?_⟩
  calc
    zeroFieldTrial t q - zeroFieldTrial t 0 ≤ t * (1 - t) * q ^ 2 / 4 + C * q ^ 3 :=
      hR q ⟨hq.le, hq₁⟩
    _ ≤ -a / 2 * q ^ 2 := by nlinarith [hcoeff, hmul, mul_assoc C q (q ^ 2)]
    _ < 0 := hneg

theorem zeroFieldMoment_of_trial {t : ℝ} {Φ : OrderParameter → ℝ} {μ : OrderParameter}
    (ht : 1 < t) (hμ : IsParisiMinimizer Φ μ) (hEval : ZeroFieldDiracEvaluation t Φ)
    (hR : ZeroFieldTrialUpperRemainder t) : 0 < overlapMoment μ 2 := by
  have hn : 0 ≤ overlapMoment μ 2 := integral_nonneg fun _ => sq_nonneg _
  by_contra! h
  have hμ₀ := (overlapMoment_two_eq_zero_iff μ).mp (le_antisymm h hn)
  obtain ⟨q, _, hq⟩ := zeroFieldTrial_improves ht hR
  have hbetter : Φ (orderDirac q) < Φ μ := by rw [hμ₀, hEval q, hEval]; exact hq
  exact hbetter.not_ge (hμ (orderDirac q))

theorem zeroFieldMoment_of_diracEvaluation {t : ℝ} {Φ : OrderParameter → ℝ}
    {μ : OrderParameter} (ht : 1 < t) (hμ : IsParisiMinimizer Φ μ)
    (hEval : ZeroFieldDiracEvaluation t Φ) : 0 < overlapMoment μ 2 :=
  zeroFieldMoment_of_trial ht hμ hEval (zeroFieldTrial_upperRemainder (by linarith))

private theorem cumulative_orderDirac (q : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    cumulative (orderDirac q) x = if (q : ℝ) ≤ x then 1 else 0 := by
  classical
  change ((Measure.dirac q) {a : Set.Icc (0 : ℝ) 1 | (a : ℝ) ≤ x}).toReal = _
  rw [Measure.dirac_apply' _ (measurableSet_le continuous_subtype_val.measurable measurable_const)]
  by_cases h : (q : ℝ) ≤ x <;> simp [h]

private theorem integrable_exp_normal_affine (x s : ℝ) :
    Integrable (fun z => Real.exp (x + s * z)) standardNormal := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) s).const_mul (Real.exp x)
  simpa only [Real.exp_add, standardNormal] using h

private theorem integral_exp_normal_affine (x s : ℝ) :
    (∫ z, Real.exp (x + s * z) ∂standardNormal) = Real.exp x * Real.exp (s ^ 2 / 2) := by
  simp_rw [Real.exp_add, integral_const_mul]
  change Real.exp x * mgf (fun z => z) (gaussianReal 0 1) s = _
  simp [mgf_fun_id_gaussianReal]

private theorem gaussian_logCosh_tilt_one (x s : ℝ) :
    Real.log (∫ z, Real.exp (Real.log (2 * Real.cosh (x + s * z))) ∂standardNormal) =
      Real.log (2 * Real.cosh x) + s ^ 2 / 2 := by
  have hcosh (y : ℝ) : 2 * Real.cosh y = Real.exp y + Real.exp (-y) := by
    rw [Real.cosh_eq]
    ring
  simp_rw [Real.exp_log (show 0 < 2 * Real.cosh _ by positivity), hcosh,
    show ∀ z : ℝ, -(x + s * z) = -x + -s * z by intro z; ring]
  rw [integral_add (integrable_exp_normal_affine x s) (integrable_exp_normal_affine (-x) (-s)),
    integral_exp_normal_affine, integral_exp_normal_affine, neg_sq]
  rw [← add_mul, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]

private theorem gridDiracInterior (t : ℝ) (q : Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (h₀ : 0 < (q : ℝ)) (h₁ : (q : ℝ) < 1) :
    gridValue t (orderDirac q) [0, q, 1] 0 =
      (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * (q : ℝ)) * z)) ∂standardNormal) +
      t * (1 - (q : ℝ)) / 2 := by
  have hc₀ : cumulative (orderDirac q) 0 = 0 := by simp [cumulative_orderDirac, not_le.mpr h₀]
  have hcq : cumulative (orderDirac q) q = 1 := by simp [cumulative_orderDirac]
  simp only [gridValue, hc₀, lt_self_iff_false, ite_false, sub_zero, zero_add, hcq,
    zero_lt_one, ite_true, inv_one, one_mul, gaussian_logCosh_tilt_one,
    Real.sq_sqrt (mul_nonneg ht (sub_nonneg.mpr h₁.le))]
  rw [integral_add (standard_logCosh_integrable _) (integrable_const _)]
  simp

private theorem trialGrid_orderDirac (q : Set.Icc (0 : ℝ) 1) (nodes : List ℝ)
    (hhead : nodes.head? = some 0) (hlast : nodes.getLast? = some 1)
    (horder : nodes.Pairwise (· < ·)) (hmem : (q : ℝ) ∈ nodes) :
    IsTrialGrid (orderDirac q) nodes := by
  refine ⟨hhead, hlast, horder, ?_⟩
  change ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂Measure.dirac q, (x : ℝ) ∈ nodes
  filter_upwards [ae_eq_dirac (a := q) (fun x => x)] with x hx
  have heq : x = q := hx
  subst x
  exact hmem

private theorem gridDiracAtZero (t : ℝ) (q : Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (hq : (q : ℝ) = 0) :
    gridValue t (orderDirac q) [0, 1] 0 =
      (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * (q : ℝ)) * z)) ∂standardNormal) +
      t * (1 - (q : ℝ)) / 2 := by
  have hc : cumulative (orderDirac q) 0 = 1 := by simp [cumulative_orderDirac, hq]
  simp [gridValue, hc, hq]
  simpa [Real.sq_sqrt ht] using (gaussian_logCosh_tilt_one 0 (Real.sqrt t))

private theorem gridDiracAtOne (t : ℝ) (q : Set.Icc (0 : ℝ) 1) (hq : (q : ℝ) = 1) :
    gridValue t (orderDirac q) [0, 1] 0 =
      (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * (q : ℝ)) * z)) ∂standardNormal) +
      t * (1 - (q : ℝ)) / 2 := by
  have hc : cumulative (orderDirac q) 0 = 0 := by norm_num [cumulative_orderDirac, hq]
  simp [gridValue, hc, hq]

private theorem fixedField_eval_orderDirac (t : ℝ) (U : OrderParameter → ℝ → ℝ)
    (ht : 0 ≤ t) (hU : IsFixedFieldGridExtension t U) (q : Set.Icc (0 : ℝ) 1) :
    U (orderDirac q) 0 =
      (∫ z, Real.log (2 * Real.cosh (Real.sqrt (t * (q : ℝ)) * z)) ∂standardNormal) +
      t * (1 - (q : ℝ)) / 2 := by
  by_cases h₀ : (q : ℝ) = 0
  · have hGrid := trialGrid_orderDirac q [0, 1] rfl rfl
      (by simp) (by simp [h₀])
    rw [hU.2 (orderDirac q) [0, 1] hGrid 0]
    exact gridDiracAtZero t q ht h₀
  by_cases h₁ : (q : ℝ) = 1
  · have hGrid := trialGrid_orderDirac q [0, 1] rfl rfl
      (by simp) (by simp [h₁])
    rw [hU.2 (orderDirac q) [0, 1] hGrid 0]
    exact gridDiracAtOne t q h₁
  have h₀' : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1 (Ne.symm h₀)
  have h₁' : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 h₁
  have hGrid := trialGrid_orderDirac q [0, q, 1] rfl rfl (by simp [h₀', h₁']) (by simp)
  rw [hU.2 (orderDirac q) [0, q, 1] hGrid 0]
  exact gridDiracInterior t q ht h₀' h₁'

theorem zeroFieldDiracEvaluation_of_grid {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    {Φ : OrderParameter → ℝ} (ht : 0 ≤ t) (hgrid : ScalarGridResults t U)
    (hΦ : IsParisiFunctional t 0 Φ) : ZeroFieldDiracEvaluation t Φ := by
  intro q
  rw [hgrid.average 0 Φ le_rfl hΦ]
  simp only [Real.sqrt_zero, zero_mul, integral_const, probReal_univ, one_smul]
  rw [fixedField_eval_orderDirac t U ht hgrid.fixedField q, overlapMoment_dirac, zeroFieldTrial]
  ring

theorem zeroFieldMoment_of_grid {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    {Φ : OrderParameter → ℝ} {μ : OrderParameter} (ht : 1 < t)
    (hgrid : ScalarGridResults t U) (hΦ : IsParisiFunctional t 0 Φ)
    (hμ : IsParisiMinimizer Φ μ) : 0 < overlapMoment μ 2 :=
  zeroFieldMoment_of_diracEvaluation ht hμ
    (zeroFieldDiracEvaluation_of_grid (by linarith) hgrid hΦ)

def pointMassStabilityIntegral (t γ q : ℝ) : ℝ :=
  ∫ z, (Real.cosh (Real.sqrt (γ + t * q) * z))⁻¹ ^ 4 ∂standardNormal

def NecessaryPointMassStability (t γ : ℝ) (Φ : OrderParameter → ℝ) : Prop :=
  ∀ q : Set.Icc (0 : ℝ) 1, IsParisiMinimizer Φ (orderDirac q) →
    t * pointMassStabilityIntegral t γ q ≤ 1

theorem positiveFieldVariance_of_instability {t γ : ℝ} {Φ : OrderParameter → ℝ}
    {μ : OrderParameter} (hμ : IsParisiMinimizer Φ μ)
    (hStability : NecessaryPointMassStability t γ Φ)
    (hLarge : ∀ q : Set.Icc (0 : ℝ) 1, 1 < t * pointMassStabilityIntegral t γ q) :
    0 < overlapVariance μ := by
  by_contra! h
  obtain ⟨q, rfl⟩ := (overlapVariance_eq_zero_iff μ).mp
    (le_antisymm h (overlapVariance_nonneg μ))
  exact (hLarge q).not_ge (hStability q hμ)

end
end SpinGlass
