-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS021

open MeasureTheory Set SpinGlass.BP.GRID0 SpinGlass.BP.GS

theorem main : SpinGlass.BP.GS.SupportTailOptimal := by
  intro hGM V _ p hp hc hmin hcont hvar q hq s hs
  obtain ⟨hh0, hh1, hhp, hae⟩ := hp.2.2

  have hgc : ContinuousOn (fun r : ℝ ↦ p.meanOverlap r - r) (Icc (0 : ℝ) 1) :=
    hcont.sub continuousOn_id
  have hI : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun r : ℝ ↦ p.meanOverlap r - r) volume a b := fun a ha b hb ↦
    (hgc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hK : ∀ r ∈ Icc (0 : ℝ) 1, p.massVariationLowerTail r =
      (∫ t in (0 : ℝ)..1, p.meanOverlap t - t) - ∫ t in (0 : ℝ)..r, p.meanOverlap t - t := by
    intro r hr
    have h01 := hI 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h0r := hI 0 ⟨le_rfl, zero_le_one⟩ r hr
    show (∫ t in r..1, p.meanOverlap t - t) = _
    rw [← intervalIntegral.integral_interval_sub_left h01 h0r]
  have hPint : IntegrableOn (fun r : ℝ ↦ p.meanOverlap r - r) (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hgc.integrableOn_Icc
  have hPcont : ContinuousOn (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, p.meanOverlap t - t)
      (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval hPint
    rwa [uIcc_of_le zero_le_one] at this
  have hKcont : ContinuousOn (fun r : ℝ ↦ p.massVariationLowerTail r) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub hPcont).congr (fun r hr ↦ hK r hr)
  have hKc : Continuous (fun x : Icc (0 : ℝ) 1 ↦ p.massVariationLowerTail (x : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp hKcont
  have hKi : Integrable (fun x : Icc (0 : ℝ) 1 ↦ p.massVariationLowerTail (x : ℝ))
      (p.law : Measure (Icc (0 : ℝ) 1)) :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x : Icc (0 : ℝ) 1, p.massVariationLowerTail (x : ℝ)
      ∂(p.law : Measure (Icc (0 : ℝ) 1)) := ⟨_, rfl⟩

  have hgrid : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ p.levels → J ≤ p.massVariationLowerTail (t : ℝ) := by
    intro t ht
    let η0 : OrderParameter := ⟨Measure.dirac t, Measure.dirac.isProbabilityMeasure⟩
    have hfin : Set.Finite {r : ℝ | r ∈ p.levels} :=
      (p.levels.toFinset.finite_toSet).subset (fun r hr ↦ Finset.mem_coe.2 (List.mem_toFinset.2 hr))
    have hmeas : MeasurableSet {x : Icc (0 : ℝ) 1 | (x : ℝ) ∈ p.levels} :=
      hfin.measurableSet.preimage measurable_subtype_coe
    have hη0 : IsTrialGrid η0 p.levels :=
      ⟨hh0, hh1, hhp, (ae_dirac_iff hmeas).2 ht⟩
    have hV := hvar η0 hη0
    dsimp only [HasTrialEnergyVariation] at hV
    obtain ⟨_, hderiv, hd⟩ := hV
    have hdirac : ∫ r : Icc (0 : ℝ) 1, p.massVariationLowerTail (r : ℝ) ∂(η0 : Measure _) =
        p.massVariationLowerTail (t : ℝ) := by
      rw [show ((η0 : OrderParameter) : Measure _) = Measure.dirac t from rfl, integral_dirac]
    rw [hdirac] at hd
    have hmix := hGM p.law η0 p.levels hp.2.2 hη0
    have hm0 : mix p.law η0 0 = p.law := hmix.1
    have hfmin : ∀ θ ∈ Icc (0 : ℝ) 1,
        (mixtureTrial p η0 0).energy ≤ (mixtureTrial p η0 θ).energy := by
      intro θ hθ
      have h0 : (mixtureTrial p η0 0).energy = p.energy := by
        unfold mixtureTrial Trial.energy
        rw [hm0]
      rw [h0]
      exact hmin.2 _ (hmix.2.2 θ hθ).1
    have hlm : IsLocalMinOn (fun θ ↦ (mixtureTrial p η0 θ).energy) (Icc (0 : ℝ) 1) 0 :=
      (isMinOn_iff.2 hfmin).isLocalMinOn
    have hpos : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
      mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
    have hnn := hlm.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt hpos
    simp at hnn
    rw [← hJ] at hd
    rw [hd] at hnn
    have hc2 : 0 < p.variances.2.1 / 2 := by positivity
    have hmul := (mul_nonneg_iff_of_pos_left hc2).1 hnn
    linarith

  have hnonneg : 0 ≤ᵐ[(p.law : Measure (Icc (0 : ℝ) 1))]
      fun x : Icc (0 : ℝ) 1 ↦ p.massVariationLowerTail (x : ℝ) - J := by
    filter_upwards [hae] with x hx
    exact sub_nonneg.2 (hgrid x hx)
  have hint : Integrable (fun x : Icc (0 : ℝ) 1 ↦ p.massVariationLowerTail (x : ℝ) - J)
      (p.law : Measure (Icc (0 : ℝ) 1)) :=
    hKi.sub (integrable_const J)
  have hzero0 : ∫ x : Icc (0 : ℝ) 1, (p.massVariationLowerTail (x : ℝ) - J)
      ∂(p.law : Measure (Icc (0 : ℝ) 1)) = 0 := by
    rw [integral_sub hKi (integrable_const J), integral_const, ← hJ]
    simp
  have hae0 : ∀ᵐ x : Icc (0 : ℝ) 1 ∂(p.law : Measure (Icc (0 : ℝ) 1)),
      p.massVariationLowerTail (x : ℝ) - J = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hzero0

  have hqne : (p.law : Measure (Icc (0 : ℝ) 1)) {q} ≠ 0 := by
    intro h
    unfold atom at hq
    rw [h] at hq
    simp at hq
  have hqzero : p.massVariationLowerTail (q : ℝ) - J = 0 := by
    by_contra hne
    have hsub : ({q} : Set (Icc (0 : ℝ) 1)) ⊆
        {x : Icc (0 : ℝ) 1 | ¬ (p.massVariationLowerTail (x : ℝ) - J = 0)} :=
      Set.singleton_subset_iff.2 hne
    have hnull : (p.law : Measure (Icc (0 : ℝ) 1))
        {x : Icc (0 : ℝ) 1 | ¬ (p.massVariationLowerTail (x : ℝ) - J = 0)} = 0 :=
      ae_iff.1 hae0
    exact hqne (measure_mono_null hsub hnull)
  linarith [hgrid s hs]

end SpinGlass.W.GS021

end
