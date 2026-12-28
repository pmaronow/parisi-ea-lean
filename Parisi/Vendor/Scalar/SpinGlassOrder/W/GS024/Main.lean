-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace SpinGlass.W.GS024

open SpinGlass.BP.GS MeasureTheory Set

private theorem integral_const_sub_id (c a b : ℝ) :
    ∫ r in a..b, (c - r) = (b - a) * c - (b ^ 2 - a ^ 2) / 2 := by
  have hid : IntervalIntegrable (fun r : ℝ => r) volume a b :=
    (continuous_id.intervalIntegrable a b : _)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]

private theorem forward_bound (M : ℝ → ℝ) (q δ : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hc : ContinuousOn M (Icc 0 1)) (hm : MonotoneOn M (Icc 0 1)) (hqd : q + δ ≤ 1)
    (hint : ∫ r in q..(q + δ), (M r - r) ≤ 0) : M q - q ≤ δ / 2 := by
  have hsub : Icc q (q + δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hq.1 hqd
  have hcont : ContinuousOn (fun r => M r - r) (uIcc q (q + δ)) := by
    rw [uIcc_of_le (by linarith)]
    exact (hc.mono hsub).sub continuousOn_id
  have hI : IntervalIntegrable (fun r => M r - r) volume q (q + δ) :=
    hcont.intervalIntegrable
  have hA : IntervalIntegrable (fun r => M q - r) volume q (q + δ) :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hmono : ∫ r in q..(q + δ), (M q - r) ≤ ∫ r in q..(q + δ), (M r - r) := by
    refine intervalIntegral.integral_mono_on (by linarith) hA hI ?_
    intro r hr
    have hr0 : r ∈ Icc (0 : ℝ) 1 := hsub ⟨hr.1, hr.2⟩
    have := hm hq hr0 hr.1
    linarith
  rw [integral_const_sub_id] at hmono
  nlinarith

private theorem backward_bound (M : ℝ → ℝ) (q δ : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hc : ContinuousOn M (Icc 0 1)) (hm : MonotoneOn M (Icc 0 1)) (hqd : 0 ≤ q - δ)
    (hint : 0 ≤ ∫ r in (q - δ)..q, (M r - r)) : -(δ / 2) ≤ M q - q := by
  have hsub : Icc (q - δ) q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hqd hq.2
  have hcont : ContinuousOn (fun r => M r - r) (uIcc (q - δ) q) := by
    rw [uIcc_of_le (by linarith)]
    exact (hc.mono hsub).sub continuousOn_id
  have hI : IntervalIntegrable (fun r => M r - r) volume (q - δ) q :=
    hcont.intervalIntegrable
  have hA : IntervalIntegrable (fun r => M q - r) volume (q - δ) q :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hmono : ∫ r in (q - δ)..q, (M r - r) ≤ ∫ r in (q - δ)..q, (M q - r) := by
    refine intervalIntegral.integral_mono_on (by linarith) hI hA ?_
    intro r hr
    have hr0 : r ∈ Icc (0 : ℝ) 1 := hsub ⟨hr.1, hr.2⟩
    have := hm hr0 hq hr.2
    linarith
  rw [integral_const_sub_id] at hmono
  nlinarith

theorem main : SpinGlass.BP.GS.HalfMeshFromNeighborSigns := by
  unfold HalfMeshFromNeighborSigns
  intro M q δ hq hδ hc hm hrange hN
  unfold NeighborSigns at hN
  obtain ⟨hF, hB⟩ := hN
  have hq0 := hrange q hq
  have hup : M q - q ≤ δ / 2 := by
    by_cases hq1 : q < 1
    · obtain ⟨hqd, hint⟩ := hF hq1
      exact forward_bound M q δ hq hδ hc hm hqd hint
    · have hq1' : q = 1 := le_antisymm hq.2 (not_lt.mp hq1)
      have : M q ≤ 1 := hq0.2
      linarith
  have hlo : -(δ / 2) ≤ M q - q := by
    by_cases hq0' : 0 < q
    · obtain ⟨hqd, hint⟩ := hB hq0'
      exact backward_bound M q δ hq hδ hc hm hqd hint
    · have hqz : q = 0 := le_antisymm (not_lt.mp hq0') hq.1
      have : 0 ≤ M q := hq0.1
      linarith
  rw [abs_le]
  constructor <;> linarith

end SpinGlass.W.GS024
