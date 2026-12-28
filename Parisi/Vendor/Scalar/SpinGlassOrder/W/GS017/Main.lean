-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace SpinGlass.W.GS017

open MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

noncomputable section

def clampExt (f : ℝ → ℝ) : ℝ → ℝ := fun r => f (projIcc (0 : ℝ) 1 zero_le_one r : ℝ)

theorem clampExt_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Continuous (clampExt f) :=
  (continuousOn_iff_continuous_domRestrict.1 hf).comp continuous_projIcc

theorem clampExt_eq_of_mem {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    clampExt f r = f r := by
  unfold clampExt
  rw [projIcc_of_mem zero_le_one hr]

theorem cdf_identity (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (η : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    Integrable (fun q : Icc (0 : ℝ) 1 => ∫ r in (q : ℝ)..1, f r) (η : Measure (Icc (0 : ℝ) 1)) ∧
    (∫ q : Icc (0 : ℝ) 1, (∫ r in (q : ℝ)..1, f r) ∂(η : Measure (Icc (0 : ℝ) 1))) =
      ∫ r, clampExt f r * cumulative η r ∂(volume.restrict (Icc (0 : ℝ) 1)) ∧
    Integrable (fun r => clampExt f r * cumulative η r)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hgC : ∀ r, ‖clampExt f r‖ ≤ C := fun r => hC _ (projIcc (0 : ℝ) 1 zero_le_one r).2
  have hgc : Continuous (clampExt f) := clampExt_continuous hf
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ν : Measure (Icc (0 : ℝ) 1) := (η : Measure (Icc (0 : ℝ) 1))
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  let upper : Set (ℝ × Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) ≤ p.1}
  let G : ℝ × Icc (0 : ℝ) 1 → ℝ := upper.indicator (fun p => clampExt f p.1)
  have hUpper : MeasurableSet upper :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_fst
  have hG : Measurable G := (hgc.measurable.comp measurable_fst).indicator hUpper
  have hGb : ∀ p, ‖G p‖ ≤ C := by
    intro p
    dsimp only [G]
    by_cases h : p ∈ upper
    · rw [indicator_of_mem h]
      exact hgC _
    · rw [indicator_of_notMem h, norm_zero]
      exact le_trans (norm_nonneg _) (hgC 0)
  have hInt : Integrable G (μ.prod ν) :=
    Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hGb)

  have hK : ∀ q : Icc (0 : ℝ) 1, (∫ r : ℝ, G (r, q) ∂μ) = ∫ r in (q : ℝ)..1, f r := by
    intro q
    have hq := q.property
    have hfun : (fun r : ℝ => G (r, q)) = (Ici (q : ℝ)).indicator (clampExt f) := by
      funext r
      by_cases h : (q : ℝ) ≤ r
      · simp [G, upper, h]
      · simp [G, upper, h]
    rw [hfun, integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici (q : ℝ) ∩ Icc (0 : ℝ) 1 = Icc (q : ℝ) 1 := by
      ext r
      constructor
      · rintro ⟨h1, _, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hq.1.trans h1, h2⟩
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.2]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hq.2] at hr
    exact clampExt_eq_of_mem ⟨hq.1.trans hr.1, hr.2⟩

  have hR : ∀ r : ℝ, (∫ s : Icc (0 : ℝ) 1, G (r, s) ∂ν) = clampExt f r * cumulative η r := by
    intro r
    have hfun : (fun s : Icc (0 : ℝ) 1 => G (r, s)) =
        {s : Icc (0 : ℝ) 1 | (s : ℝ) ≤ r}.indicator (fun _ => clampExt f r) := by
      funext s
      by_cases h : (s : ℝ) ≤ r
      · simp [G, upper, h]
      · simp [G, upper, h]
    have hm : MeasurableSet {s : Icc (0 : ℝ) 1 | (s : ℝ) ≤ r} :=
      measurableSet_le measurable_subtype_coe measurable_const
    rw [hfun, integral_indicator_const _ hm]
    simp only [ν, cumulative, measureReal_def, smul_eq_mul]
    ring
  have hSwap := integral_integral_swap (μ := μ) (ν := ν) (f := fun x y => G (x, y)) hInt
  have hIntK : Integrable (fun q : Icc (0 : ℝ) 1 => ∫ r : ℝ, G (r, q) ∂μ) ν :=
    hInt.integral_prod_right
  have hIntR : Integrable (fun r : ℝ => ∫ s : Icc (0 : ℝ) 1, G (r, s) ∂ν) μ :=
    hInt.integral_prod_left
  have hKint : Integrable (fun q : Icc (0 : ℝ) 1 => ∫ r in (q : ℝ)..1, f r) ν :=
    hIntK.congr (ae_of_all _ fun q => hK q)
  have hEq : (∫ q : Icc (0 : ℝ) 1, (∫ r in (q : ℝ)..1, f r) ∂ν) =
      ∫ r, clampExt f r * cumulative η r ∂μ := by
    have hL : (∫ q : Icc (0 : ℝ) 1, (∫ r in (q : ℝ)..1, f r) ∂ν) =
        ∫ q : Icc (0 : ℝ) 1, (∫ r : ℝ, G (r, q) ∂μ) ∂ν :=
      integral_congr_ae (ae_of_all _ fun q => (hK q).symm)
    have hRR : (∫ r : ℝ, (∫ s : Icc (0 : ℝ) 1, G (r, s) ∂ν) ∂μ) =
        ∫ r, clampExt f r * cumulative η r ∂μ :=
      integral_congr_ae (ae_of_all _ hR)
    rw [hL, ← hSwap, hRR]
  have hIntR' : Integrable (fun r : ℝ => clampExt f r * cumulative η r) μ :=
    hIntR.congr (ae_of_all _ hR)
  exact ⟨hKint, hEq, hIntR'⟩

theorem main : SpinGlass.BP.GS.CdfTailPairing := by
  intro f hf ν η
  dsimp only
  obtain ⟨hKν, hEν, hIν⟩ := cdf_identity f hf ν
  obtain ⟨hKη, hEη, hIη⟩ := cdf_identity f hf η
  refine ⟨hKν, hKη, ?_⟩
  rw [hEη, hEν, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_sub hIη hIν]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [clampExt_eq_of_mem hr]
  ring

end

end SpinGlass.W.GS017
