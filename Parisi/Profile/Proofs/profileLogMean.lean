module
public import Parisi.Profile.Statements.Bounds

namespace Parisi.Profile.Proofs

open MeasureTheory

private theorem log_le_tangent (x M : ℝ) (hx : 0 < x) (hM : 0 < M) :
    Real.log x ≤ x / M - 1 + Real.log M := by
  have h1 : Real.log (x / M) ≤ x / M - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hM)
  have h2 : Real.log (x / M) = Real.log x - Real.log M :=
    Real.log_div hx.ne' hM.ne'
  linarith

private theorem mul_exp_pos (b v : ℝ) (hb : 0 < b) : 0 < b * Real.exp v :=
  mul_pos hb (Real.exp_pos v)

private theorem log_mul_exp (b v : ℝ) (hb : 0 < b) :
    Real.log (b * Real.exp v) = Real.log b + v := by
  rw [Real.log_mul hb.ne' (Real.exp_pos v).ne', Real.log_exp]

public theorem profileLogMean : Parisi.profileLogMeanStatement := by
  intro A _ μ _ X b v hb hX hXi hlogi hmean
  have hM : 0 < b * Real.exp v := mul_exp_pos b v hb
  have hpt : ∀ x, Real.log (X x) ≤ (X x / (b * Real.exp v) - 1) + Real.log (b * Real.exp v) :=
    fun x => by
      have := log_le_tangent (X x) (b * Real.exp v) (hX x) hM
      linarith
  have hXdiv : Integrable (fun x => X x / (b * Real.exp v)) μ := hXi.div_const _
  have hA : Integrable (fun x => X x / (b * Real.exp v) - 1) μ :=
    hXdiv.sub (integrable_const 1)
  have hRint : Integrable (fun x => (X x / (b * Real.exp v) - 1) + Real.log (b * Real.exp v)) μ :=
    hA.add (integrable_const _)
  have hmono : (∫ x, Real.log (X x) ∂μ) ≤
      ∫ x, (X x / (b * Real.exp v) - 1) + Real.log (b * Real.exp v) ∂μ :=
    integral_mono hlogi hRint hpt
  have hsub : (∫ x, (X x / (b * Real.exp v) - 1) ∂μ) =
      (∫ x, X x / (b * Real.exp v) ∂μ) - 1 := by
    rw [integral_sub hXdiv (integrable_const 1)]
    simp
  have hdiv : (∫ x, X x / (b * Real.exp v) ∂μ) = 1 := by
    rw [integral_div, hmean, div_self hM.ne']
  have hcalc : (∫ x, (X x / (b * Real.exp v) - 1) + Real.log (b * Real.exp v) ∂μ) =
      Real.log (b * Real.exp v) := by
    rw [integral_add hA (integrable_const _), hsub, hdiv]
    simp
  rw [hcalc, log_mul_exp b v hb] at hmono
  exact hmono
