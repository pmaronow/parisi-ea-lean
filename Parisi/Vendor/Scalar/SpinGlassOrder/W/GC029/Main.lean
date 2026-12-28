-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC029

open MeasureTheory Set intervalIntegral
open scoped NNReal Topology

theorem ac_of_primitive {g h : ℝ → ℝ} {c : ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hh : ∀ r ∈ Icc (0 : ℝ) 1, h r = c + ∫ s in (0 : ℝ)..r, g s) :
    AbsolutelyContinuousOnInterval h 0 1 := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 1 :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac := hconst.add (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine hac.congr ?_
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  exact (hh r hr).symm

theorem main : SpinGlass.BP.GC.TraceRegularity := by
  intro hCDF V _ p hp hcont hnn hint hint2 hprim

  have hI : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable p.overlapSlope volume x y := fun x hx y hy =>
    hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hx)
      (by rw [uIcc_of_le zero_le_one]; exact hy))
  have hJ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ -(cumulative p.law s * p.overlapSlope s)) volume x y :=
    fun x hx y hy => (hint2.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hx)
      (by rw [uIcc_of_le zero_le_one]; exact hy))).neg

  have hF : ∀ r ∈ Icc (0 : ℝ) 1,
      p.meanOverlap r = p.meanOverlap 0 + ∫ s in (0 : ℝ)..r, p.overlapSlope s :=
    fun r hr => by linarith [(hprim r hr).1]
  have hG : ∀ r ∈ Icc (0 : ℝ) 1, p.meanHessianTrace r =
      p.meanHessianTrace 0 + ∫ s in (0 : ℝ)..r, -(cumulative p.law s * p.overlapSlope s) := by
    intro r hr
    rw [intervalIntegral.integral_neg]
    linarith [(hprim r hr).2]

  have hACF : AbsolutelyContinuousOnInterval p.meanOverlap 0 1 :=
    ac_of_primitive hint hF
  have hACG : AbsolutelyContinuousOnInterval p.meanHessianTrace 0 1 :=
    ac_of_primitive (hJ 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)) hG

  have hmono : MonotoneOn p.meanOverlap (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have e := intervalIntegral.integral_interval_sub_left
      (hI 0 (left_mem_Icc.2 zero_le_one) y hy) (hI 0 (left_mem_Icc.2 zero_le_one) x hx)
    have hnonneg : 0 ≤ ∫ s in x..y, p.overlapSlope s :=
      intervalIntegral.integral_nonneg hxy (fun u hu => hnn u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩)
    linarith [hF x hx, hF y hy]
  refine ⟨hmono, hACF, hACG, ?_⟩
  intro l u hcell r hr
  obtain ⟨hl0, hlu, hu1, _⟩ := id hcell
  have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨hl0, hlu.le.trans hu1⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hl0.trans hr.1, hr.2.trans hu1⟩
  have hsub : Icc l u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl0 hu1
  have hcont' : ContinuousOn p.overlapSlope (Icc l u) := hcont.mono hsub
  have hmeas : StronglyMeasurableAtFilter p.overlapSlope (𝓝[Icc l u] r) volume :=
    hcont'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
  have : Fact (r ∈ Icc l u) := ⟨hr⟩

  have hFint : HasDerivWithinAt (fun t ↦ ∫ s in l..t, p.overlapSlope s)
      (p.overlapSlope r) (Icc l u) r :=
    intervalIntegral.integral_hasDerivWithinAt_right (hI l hlI r hrI) hmeas
      (hcont'.continuousWithinAt hr)

  have hFl : ∀ t ∈ Icc l u,
      p.meanOverlap t = p.meanOverlap l + ∫ s in l..t, p.overlapSlope s := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hl0.trans ht.1, ht.2.trans hu1⟩
    have e := intervalIntegral.integral_interval_sub_left
      (hI 0 (left_mem_Icc.2 zero_le_one) t htI) (hI 0 (left_mem_Icc.2 zero_le_one) l hlI)
    linarith [hF t htI, hF l hlI]

  have hae : ∀ t ∈ Icc l u,
      ∫ s in l..t, -(cumulative p.law s * p.overlapSlope s) =
        -(cumulative p.law l) * ∫ s in l..t, p.overlapSlope s := by
    intro t ht
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun s hs => ?_) (measure_singleton u)
    by_contra hsu
    apply hs
    intro hIoc
    rw [uIoc_of_le ht.1] at hIoc
    have hsu' : s ≠ u := hsu
    have hsIco : s ∈ Ico l u := ⟨hIoc.1.le, lt_of_le_of_ne (hIoc.2.trans ht.2) hsu'⟩
    have hcum : cumulative p.law s = cumulative p.law l :=
      (hCDF V p hp).2.2 l u hcell s hsIco
    simp only [hcum]
    ring

  have hGl : ∀ t ∈ Icc l u,
      p.meanHessianTrace t = p.meanHessianTrace l +
        -(cumulative p.law l) * ∫ s in l..t, p.overlapSlope s := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hl0.trans ht.1, ht.2.trans hu1⟩
    have e := intervalIntegral.integral_interval_sub_left
      (hJ 0 (left_mem_Icc.2 zero_le_one) t htI) (hJ 0 (left_mem_Icc.2 zero_le_one) l hlI)
    rw [← hae t ht]
    linarith [hG t htI, hG l hlI]
  refine ⟨?_, ?_⟩
  ·
    have hd := hFint.const_add (p.meanOverlap l)
    exact hd.congr (fun t ht => hFl t ht) (by rw [hFl r hr])
  ·
    have hd := (hFint.const_mul (-(cumulative p.law l))).const_add (p.meanHessianTrace l)
    exact hd.congr (fun t ht => hGl t ht) (by rw [hGl r hr])

end SpinGlass.W.GC029
