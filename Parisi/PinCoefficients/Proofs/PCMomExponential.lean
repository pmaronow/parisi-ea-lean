module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory Parisi.Spatial Parisi.PC.Mom

private lemma tilt_eq_exp_scaled {I : Type} [Fintype I] (n : ℕ) (a z : I → ℝ) :
    tilt n a z = Real.exp (∑ c, ((n : ℝ) * a c) * z c) := by
  unfold tilt linForm
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma measurable_exp_scaled {I : Type} [Fintype I] (n : ℕ) (a : I → ℝ) :
    Measurable (fun z : I → ℝ => Real.exp (∑ c, ((n : ℝ) * a c) * z c)) := by
  have hsum : Measurable (fun z : I → ℝ => ∑ c, ((n : ℝ) * a c) * z c) :=
    Finset.measurable_sum _ fun c _ => measurable_const.mul (measurable_pi_apply c)
  exact Real.continuous_exp.measurable.comp hsum

private lemma sum_scaled_sq {I : Type} [Fintype I] (n : ℕ) (a : I → ℝ) :
    (∑ c, ((n : ℝ) * a c) ^ 2) = (n : ℝ) ^ 2 * ∑ c, a c ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

public theorem PCMomExponential : Parisi.PCMomExponentialStatement := by
  intro d L B a n t μ v h1 h2 h3 h4
  have hfun : tilt n a = fun z => Real.exp (∑ c, v c * z c) :=
    funext (tilt_eq_exp_scaled n a)
  have hm : Measurable (tilt n a) := by
    rw [hfun]
    exact measurable_exp_scaled n a
  have hI : Integrable (tilt n a) μ := by
    rw [hfun]
    exact h3
  have hw : incidentWeight B (tilt n a) := by
    unfold incidentWeight
    refine ⟨hm, fun z w hzw => ?_⟩
    rw [tilt_eq_exp_scaled n a z, tilt_eq_exp_scaled n a w]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ incident B
    · rw [hzw c hc]
    · simp [h1 c hc]
  have hint : (∫ z, tilt n a z ∂μ) = ∫ z, Real.exp (∑ c, v c * z c) ∂μ := by
    rw [hfun]
  have hb : (n : ℝ) ^ 2 * ∑ c, a c ^ 2 ≤ (n : ℝ) ^ 2 * (4 * t * B.card) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have harg : (∑ c, v c ^ 2) / 2 ≤ 2 * t * (n : ℝ) ^ 2 * B.card := by
    have hv : (∑ c, v c ^ 2) = (n : ℝ) ^ 2 * ∑ c, a c ^ 2 := sum_scaled_sq n a
    rw [hv]
    have h5 : ((n : ℝ) ^ 2 * ∑ c, a c ^ 2) / 2 ≤ ((n : ℝ) ^ 2 * (4 * t * B.card)) / 2 := by
      linarith
    have h6 : ((n : ℝ) ^ 2 * (4 * t * B.card)) / 2 = 2 * t * (n : ℝ) ^ 2 * B.card := by
      ring
    exact h5.trans (le_of_eq h6)
  refine ⟨hw, hI, ?_⟩
  rw [hint, h4]
  exact Real.exp_le_exp.mpr harg

end Parisi.PinCoefficients.Proofs
