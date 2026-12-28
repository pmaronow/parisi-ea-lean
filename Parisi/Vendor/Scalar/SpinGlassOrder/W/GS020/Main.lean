-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace SpinGlass.W.GS020

open SpinGlass SpinGlass.BP.GRID0 MeasureTheory Filter Set Topology
open scoped Classical

noncomputable section

def testFun (F : Finset ℝ) (q : ℝ) (t : ℝ) : ℝ :=
  ∏ r ∈ F.erase q, (t - r) / (q - r)

lemma continuous_testFun (F : Finset ℝ) (q : ℝ) : Continuous (testFun F q) := by
  unfold testFun
  exact continuous_finsetProd _ fun r _ => (continuous_id.sub continuous_const).div_const _

lemma testFun_self (F : Finset ℝ) (q : ℝ) : testFun F q q = 1 := by
  unfold testFun
  apply Finset.prod_eq_one
  intro r hr
  have hne : q - r ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hr))
  exact div_self hne

lemma testFun_other (F : Finset ℝ) (q r : ℝ) (hr : r ∈ F) (hrq : r ≠ q) :
    testFun F q r = 0 := by
  unfold testFun
  apply Finset.prod_eq_zero (i := r) (Finset.mem_erase.mpr ⟨hrq, hr⟩)
  simp

def pointSet (q : ℝ) : Set (Icc (0 : ℝ) 1) := {x | (x : ℝ) = q}

def pointMass (ν : OrderParameter) (q : ℝ) : ℝ :=
  ((ν : Measure (Icc (0 : ℝ) 1)) (pointSet q)).toReal

def gridTest (F : Finset ℝ) (q : ℝ) (ν : OrderParameter) : ℝ :=
  ∫ y, testFun F q (y : ℝ) ∂(ν : Measure (Icc (0 : ℝ) 1))

lemma continuous_gridTest (F : Finset ℝ) (q : ℝ) : Continuous (gridTest F q) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun y : Icc (0 : ℝ) 1 ↦ testFun F q (y : ℝ),
      (continuous_testFun F q).comp continuous_subtype_val⟩ : C(Icc (0 : ℝ) 1, ℝ))

lemma measurableSet_point (q : ℝ) :
    MeasurableSet (pointSet q) :=
  (isClosed_eq continuous_subtype_val continuous_const).measurableSet

lemma integral_testFun_eq (F : Finset ℝ) (q : ℝ) (η : OrderParameter)
    (hη : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(η : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ F) :
    gridTest F q η = pointMass η q := by
  unfold gridTest pointMass
  have hae : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(η : Measure (Icc (0 : ℝ) 1)),
      testFun F q (x : ℝ) = Set.indicator (pointSet q) 1 x := by
    filter_upwards [hη] with x hx
    by_cases hxq : (x : ℝ) = q
    · have hm : x ∈ pointSet q := hxq
      rw [Set.indicator_of_mem hm, Pi.one_apply, hxq, testFun_self]
    · have hxn : x ∉ pointSet q := fun h => hxq h
      rw [Set.indicator_of_notMem hxn, testFun_other F q (x : ℝ) hx hxq]
  rw [integral_congr_ae hae, integral_indicator_one (measurableSet_point q)]
  rfl

lemma cumulative_eq_sum (F : Finset ℝ) (η : OrderParameter)
    (hη : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(η : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ F) (r : ℝ) :
    cumulative η r = ∑ q ∈ F, if q ≤ r then pointMass η q else 0 := by
  unfold cumulative pointMass
  have hA : (η : Measure (Icc (0 : ℝ) 1)) {x : Icc (0 : ℝ) 1 | (x : ℝ) ≤ r} =
      (η : Measure (Icc (0 : ℝ) 1))
        (⋃ q ∈ F.filter (· ≤ r), pointSet q) := by
    apply measure_congr
    filter_upwards [hη] with x hx
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop, pointSet, Set.mem_ofPred_eq]
    apply propext
    constructor
    · intro h
      exact ⟨(x : ℝ), ⟨hx, h⟩, rfl⟩
    · rintro ⟨q, ⟨_, hqr⟩, hxq⟩
      rw [← hxq] at hqr
      exact hqr
  rw [hA, measure_biUnion_finset, ENNReal.toReal_sum, Finset.sum_filter]
  · intro q _
    exact measure_ne_top _ _
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    exact (show (x : ℝ) = a from hxa).symm.trans (show (x : ℝ) = b from hxb)
  · intro q _
    exact measurableSet_point q

lemma cumulative_integral_le (F : Finset ℝ) (η ν : OrderParameter)
    (hη : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(η : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ F)
    (hν : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(ν : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ F) :
    ∫ r in (0 : ℝ)..1, |cumulative η r - cumulative ν r| ≤
      ∑ q ∈ F, |pointMass η q - pointMass ν q| := by
  have hpt : ∀ r : ℝ, |cumulative η r - cumulative ν r| ≤
      ∑ q ∈ F, |pointMass η q - pointMass ν q| := by
    intro r
    rw [cumulative_eq_sum F η hη r, cumulative_eq_sum F ν hν r, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    split_ifs <;> simp
  have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..1, |cumulative η r - cumulative ν r| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun r ↦ |cumulative η r - cumulative ν r|)
    (C := ∑ q ∈ F, |pointMass η q - pointMass ν q|)
    (fun r _ => by rw [Real.norm_eq_abs, abs_abs]; exact hpt r)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at h
  simpa using h

def massDistance (F : Finset ℝ) (ν x : OrderParameter) : ℝ :=
  ∑ q ∈ F, |gridTest F q ν - gridTest F q x|

lemma continuous_massDistance (F : Finset ℝ) (x : OrderParameter) :
    Continuous (fun ν ↦ massDistance F ν x) :=
  continuous_finsetSum _ fun q _ => ((continuous_gridTest F q).sub continuous_const).abs

lemma gridLaw_ae (levels : List ℝ) (ν : OrderParameter) (hν : IsTrialGrid ν levels) :
    ∀ᵐ x : Icc (0 : ℝ) 1 ∂(ν : Measure (Icc (0 : ℝ) 1)), (x : ℝ) ∈ levels.toFinset := by
  filter_upwards [hν.2.2.2] with x hx
  exact List.mem_toFinset.mpr hx

theorem main : SpinGlass.BP.GS.FixedGridEnergyContinuous := by
  intro V _ v levels _ hBound x hx
  unfold ContinuousWithinAt
  have hbase : Tendsto (fun ν ↦ |v.2.1 / 2| * massDistance levels.toFinset ν x)
      (𝓝[{ν : OrderParameter | IsTrialGrid ν levels}] x) (𝓝 0) := by
    have h1 : Tendsto (fun ν ↦ |v.2.1 / 2| * massDistance levels.toFinset ν x) (𝓝 x)
        (𝓝 (|v.2.1 / 2| * massDistance levels.toFinset x x)) :=
      (continuous_const.mul (continuous_massDistance levels.toFinset x)).tendsto x
    have h0 : massDistance levels.toFinset x x = 0 := by simp [massDistance]
    rw [h0, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hbase)
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [Real.norm_eq_abs]
  have hb := hBound x ν hx hν
  have hI := cumulative_integral_le levels.toFinset ν x (gridLaw_ae levels ν hν)
    (gridLaw_ae levels x hx)
  have hIeq : ∑ q ∈ levels.toFinset, |pointMass ν q - pointMass x q| =
      massDistance levels.toFinset ν x := by
    unfold massDistance
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_testFun_eq levels.toFinset q ν (gridLaw_ae levels ν hν),
      integral_testFun_eq levels.toFinset q x (gridLaw_ae levels x hx)]
  have hI' : ∫ r in (0 : ℝ)..1, |cumulative ν r - cumulative x r| ≤
      massDistance levels.toFinset ν x := hI.trans_eq hIeq
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..1, |cumulative ν r - cumulative x r| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  exact hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hI0).trans
    (mul_le_mul_of_nonneg_left hI' (abs_nonneg _)))

end

end SpinGlass.W.GS020
