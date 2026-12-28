module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory

private lemma sqrt_regroup (u a b : ℝ) (hu : 0 ≤ u) :
    Real.sqrt u * a * (Real.sqrt u * b) = u * a * b := by
  have h : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
  linear_combination (a * b) * h

private lemma sq_sqrt_abs_mul (u w : ℝ) (hu : 0 ≤ u) :
    (Real.sqrt u * |w|) ^ 2 = u * w ^ 2 := by
  rw [mul_pow, Real.sq_sqrt hu, sq_abs]

private lemma sq_sqrt_abs_pow_mul (u n : ℝ) (k : ℕ) (hu : 0 ≤ u) :
    (Real.sqrt u * |n| ^ k) ^ 2 = u * |n| ^ (2 * k) := by
  rw [mul_pow, Real.sq_sqrt hu]
  ring

public theorem PCWeightedCS : Parisi.PCWeightedCSStatement := by
  intro X _ μ hC U W N hU hW hN hU0 k hWsq hNsq
  have hf0 : ∀ x, 0 ≤ Real.sqrt (U x) * |W x| :=
    fun x => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hg0 : ∀ x, 0 ≤ Real.sqrt (U x) * |N x| ^ k :=
    fun x => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (abs_nonneg _) _)
  have hfm : Measurable (fun x => Real.sqrt (U x) * |W x|) :=
    hU.sqrt.mul (continuous_abs.measurable.comp hW)
  have hgm : Measurable (fun x => Real.sqrt (U x) * |N x| ^ k) :=
    hU.sqrt.mul ((continuous_abs.measurable.comp hN).pow_const k)
  have hf2 : Integrable (fun x => (Real.sqrt (U x) * |W x|) ^ 2) μ := by
    have e : (fun x => (Real.sqrt (U x) * |W x|) ^ 2) = fun x => U x * W x ^ 2 :=
      funext fun x => sq_sqrt_abs_mul (U x) (W x) (hU0 x)
    rw [e]
    exact hWsq
  have hg2 : Integrable (fun x => (Real.sqrt (U x) * |N x| ^ k) ^ 2) μ := by
    have e : (fun x => (Real.sqrt (U x) * |N x| ^ k) ^ 2)
        = fun x => U x * |N x| ^ (2 * k) :=
      funext fun x => sq_sqrt_abs_pow_mul (U x) (N x) k (hU0 x)
    rw [e]
    exact hNsq
  obtain ⟨hint, hle⟩ := hC _ _ hfm hgm hf0 hg0 hf2 hg2
  have e1 : (fun x => Real.sqrt (U x) * |W x| * (Real.sqrt (U x) * |N x| ^ k))
      = fun x => U x * |W x| * |N x| ^ k :=
    funext fun x => sqrt_regroup (U x) (|W x|) (|N x| ^ k) (hU0 x)
  have e2 : (fun x => (Real.sqrt (U x) * |W x|) ^ 2) = fun x => U x * W x ^ 2 :=
    funext fun x => sq_sqrt_abs_mul (U x) (W x) (hU0 x)
  have e3 : (fun x => (Real.sqrt (U x) * |N x| ^ k) ^ 2)
      = fun x => U x * |N x| ^ (2 * k) :=
    funext fun x => sq_sqrt_abs_pow_mul (U x) (N x) k (hU0 x)
  rw [e1] at hint hle
  rw [e2, e3] at hle
  exact ⟨hint, hle⟩

end Parisi.PinCoefficients.Proofs
