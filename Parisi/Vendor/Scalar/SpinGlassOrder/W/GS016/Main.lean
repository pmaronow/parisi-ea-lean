-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS016

open MeasureTheory Set SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped Interval

noncomputable section

theorem cumulative_monotone (μ : OrderParameter) : Monotone (cumulative μ) := by
  intro a b hab
  unfold cumulative
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro x hx
  exact le_trans hx hab

theorem cumulative_mem_Icc (μ : OrderParameter) (r : ℝ) : cumulative μ r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold cumulative
  have h : (μ : Measure (Icc (0 : ℝ) 1)) {x : Icc (0 : ℝ) 1 | (x : ℝ) ≤ r} ≤ 1 := prob_le_one
  have h1 : ((μ : Measure (Icc (0 : ℝ) 1)) {x : Icc (0 : ℝ) 1 | (x : ℝ) ≤ r}).toReal ≤
      ((1 : ENNReal)).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa using h1

theorem intervalIntegrable_cumulative (μ : OrderParameter) :
    IntervalIntegrable (cumulative μ) volume 0 1 :=
  (cumulative_monotone μ).intervalIntegrable

theorem intervalIntegrable_mul_cumulative (μ : OrderParameter) :
    IntervalIntegrable (fun r : ℝ => r * cumulative μ r) volume 0 1 :=
  (intervalIntegrable_cumulative μ).continuousOn_mul continuousOn_id

theorem intervalIntegrable_penalty (ν η : OrderParameter) :
    IntervalIntegrable (fun r : ℝ => (cumulative η r - cumulative ν r) * r) volume 0 1 := by
  have h : (fun r : ℝ => (cumulative η r - cumulative ν r) * r) =
      fun r : ℝ => r * cumulative η r - r * cumulative ν r := by
    funext r
    ring
  rw [h]
  exact (intervalIntegrable_mul_cumulative η).sub (intervalIntegrable_mul_cumulative ν)

theorem main : SpinGlass.BP.GS.MassPenaltyDerivative := by
  intro hmix ν η levels hν hη
  dsimp only
  refine ⟨intervalIntegrable_penalty ν η, ?_⟩

  set Iν : ℝ := ∫ r in (0 : ℝ)..1, r * cumulative ν r with hIν
  set Iη : ℝ := ∫ r in (0 : ℝ)..1, r * cumulative η r with hIη

  have hD : (∫ r in (0 : ℝ)..1, (cumulative η r - cumulative ν r) * r) = Iη - Iν := by
    have h : (fun r : ℝ => (cumulative η r - cumulative ν r) * r) =
        fun r : ℝ => r * cumulative η r - r * cumulative ν r := by
      funext r
      ring
    rw [h, intervalIntegral.integral_sub (intervalIntegrable_mul_cumulative η)
      (intervalIntegrable_mul_cumulative ν)]

  have hlin : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ r in (0 : ℝ)..1, r * cumulative (mix ν η θ) r) = Iν + θ * (Iη - Iν) := by
    intro θ hθ
    have hpt : ∀ r : ℝ, r * cumulative (mix ν η θ) r =
        (1 - θ) * (r * cumulative ν r) + θ * (r * cumulative η r) := by
      intro r
      rw [(hmix ν η levels hν hη).2.2 θ hθ |>.2 r]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_mul_cumulative ν).const_mul _)
        ((intervalIntegrable_mul_cumulative η).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hIν, ← hIη]
    ring
  rw [hD]
  have hAff : HasDerivWithinAt (fun θ : ℝ => Iν + θ * (Iη - Iν)) (Iη - Iν) (Icc (0 : ℝ) 1) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (Iη - Iν)).const_add Iν)
    rw [one_mul] at h
    exact h.hasDerivWithinAt
  exact hAff.congr_of_mem hlin (left_mem_Icc.2 zero_le_one)

end

end SpinGlass.W.GS016
