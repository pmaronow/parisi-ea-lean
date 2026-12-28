module
public import Parisi.CavityEvaluation.Statements.Limit
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem ceLimitMeasurable_of_mean (hm : ceMeanMeasurableStatement) :
    ceLimitMeasurableStatement := by
  intro h
  have hc : Measurable (coshMean h) :=
    hm (Law ℝ) ℝ (fun ν => ν.toMeasure) measurable_subtype_coe
      (fun y => 2 * Real.cosh (h + y)) (by fun_prop)
  exact ⟨hc, Real.measurable_log.comp hc⟩

theorem ceLimitData_of_fiber (hf : ceFiberStatement) (hm : ceLimitMeasurableStatement)
    (hd : ceDominateStatement) : ceLimitDataStatement := by
  intro Q hg hb h
  refine ⟨hg.mono fun ν hν => (hf ν hν h).1, ?_⟩
  exact (hd _ Q.toMeasure (ceLimitLog h) ceBudget (terminal h) (hm h).2 hb
    (hg.mono fun ν hν => (hf ν hν h).2.2.1.2.2.2.2)).1

theorem ceIntegratedError_of_fiber (hf : ceFiberErrorStatement)
    (ht : ceProductMeasurableStatement) (hr : ReplicasStatement)
    (hm : ceMeanMeasurableStatement) (hl : ceLogMeasurableStatement)
    (hz : ceLimitMeasurableStatement) (he : ceErrorMeasurableStatement)
    (hd : ceDominateStatement) : ceIntegratedErrorStatement := by
  intro Q D hg hb hD n hn h
  have hF := hg.mono fun ν hν => hf n hn ν hν h
  have hm₁ : Measurable (ceAverageLog n h) :=
    hm _ _ _ (ht hr n) _ (hl n h)
  have hm₂ := he n h (ht hr n) (hl n h) (hz h).2
  have hi := (hd _ Q.toMeasure _ ceBudget (terminal h) hm₁ hb
    (hF.mono fun _ hν => hν.2.1)).1
  have hdom : ∀ᵐ ν ∂Q.toMeasure, 0 ≤ ceError n h ν ∧
      ceError n h ν ≤ 0 + 2 * ceBudget ν / Real.sqrt n := by
    filter_upwards [hF] with ν hν
    exact ⟨integral_nonneg fun _ => abs_nonneg _, by rw [zero_add]; exact hν.2.2.2⟩
  obtain ⟨hi', hle⟩ := hd _ Q.toMeasure (ceError n h)
    (fun ν => 2 * ceBudget ν / Real.sqrt n) 0 hm₂
    ((hb.const_mul 2).div_const _) hdom
  refine ⟨hF.mono fun _ hν => hν.1, hi, hF.mono fun _ hν => hν.2.2.1, hi', hle.trans ?_⟩
  rw [zero_add, integral_div, integral_const_mul]
  exact div_le_div_of_nonneg_right (by linarith only [hD]) (Real.sqrt_nonneg _)

theorem ceEuclideanProjection_of_map : ceEuclideanProjectionStatement := by
  intro p C R n h hm
  have he : Measurable (fun y : EuclideanSpace ℝ (Fin n) => fun i : Fin n => y i) := by
    fun_prop
  exact ⟨integrable_map_measure hm.aestronglyMeasurable he.aemeasurable,
    integral_map he.aemeasurable hm.aestronglyMeasurable⟩

theorem ceCavitySubstitution_of_transfer (hb : ceBlockMeasurableStatement)
    (ht : ceProductMeasurableStatement) (hr : ReplicasStatement)
    (htr : ceTransferStatement) (hl : ceLogMeasurableStatement)
    (hs : ceSampleBoundsStatement) (he : ceEuclideanProjectionStatement) :
    ceCavitySubstitutionStatement := by
  intro p C P Q hPQ n hn h hi ho
  obtain ⟨hi', ho', eq⟩ := htr _ _ _ Q.toMeasure P.toMeasure (ceProduct n) (ceBlock p n)
    (ht hr n) (hb p n C) (hPQ n hn).symm (ceLog n h) (hl n h)
    (fun x => (hs n hn h x).2.2.2.2.1) hi ho
  have hj (R : Overlaps C) := he p C R n h (hl n h)
  have hfun : (fun R : Overlaps C => ∫ x, ceLog n h x ∂ceBlock p n R) =
      (fun R => ∫ y, ceGaussianLog n h y ∂blockNormal p R n) :=
    funext fun R => (hj R).2
  rw [hfun] at ho' eq
  exact ⟨hi'.mono fun R hR => (hj R).1.mp hR, ho', eq⟩

theorem ceEvaluationRate_of_substitution (he : ceEnvelopeMixtureStatement)
    (hl : ceLimitDataStatement) (hi : ceIntegratedErrorStatement)
    (hs : ceCavitySubstitutionStatement) (hg : ceIntegratedGapStatement) :
    ceEvaluationRateStatement := by
  intro p C P Q hP hPQ h
  obtain ⟨hν, hb, hD⟩ := he p C P Q hP hPQ
  obtain ⟨hgood, hz⟩ := hl Q hν hb h
  refine ⟨hgood, hz, ?_⟩
  intro n hn
  obtain ⟨hi₁, hi₂, _, hi₃, hle⟩ := hi Q _ hν hb hD n hn h
  rw [(hs p C P Q hPQ n hn h hi₁ hi₂).2.2]
  exact (hg Q n h hi₁ hi₂ hz hi₃).trans hle

theorem ceConvergence_of_squeeze : ceConvergenceStatement := by
  intro f a K hk
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop 0).mono fun n hn => hk n hn) (hs.const_div_atTop K)

theorem ceEvaluation_of_rate (ha : CavityApproximationStatement)
    (hr : ceEvaluationRateStatement) (hc : ceConvergenceStatement) :
    CavityEvaluationStatement := by
  refine ⟨ha, ?_⟩
  intro p C hC P Q hP hPQ h
  obtain ⟨hi, hz, hrate⟩ := hr p C P Q hP hPQ h
  exact ⟨hi, hz, tendsto_nhds_unique (((ha p C hC).2 P hP).1 h)
    (hc _ _ _ hrate)⟩

end Parisi
