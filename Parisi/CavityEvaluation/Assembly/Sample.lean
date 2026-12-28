module
public import Parisi.CavityEvaluation.Statements.Sample
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

theorem ceAverageL2_of_sum : ceAverageL2Statement := by
  intro n ν f hf
  have hs := memLp_finsetSum Finset.univ (f := fun i (x : Fin n → ℝ) => f (x i))
    fun i _ => hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν.toMeasure) i)
  unfold ceAverage
  simp only [div_eq_mul_inv]
  exact hs.mul_const (n : ℝ)⁻¹

theorem ceSampleVariance_of_scale (ha : ceAverageIntegralStatement) (hl : ceAverageL2Statement)
    (hv : ceVarianceScaleStatement) (hu : ceUnitBoundsStatement) :
    ceSampleVarianceStatement := by
  intro n hn ν h hg hf
  have hm := (ha n hn ν _ (hf.integrable (by norm_num))).2
  have hs := hl n ν _ hf
  have he := hv n hn ν _ hf
  rw [variance_eq_integral hs.aemeasurable, hm] at he
  refine ⟨(hs.sub (memLp_const (ceMean h ν))).integrable_sq, he, he.le.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact (variance_le_expectation_sq hf.aestronglyMeasurable).trans
    (integral_mono hf.integrable_sq hg fun y => (hu h y).2.1)

theorem ceScaledLog_of_young (hg : ceLogGapStatement) (hy : ceYoungStatement) :
    ceScaledLogStatement := by
  intro n h u a B b m z h₁ h₂
  obtain ⟨hu, rfl, _, hB, _⟩ := h₁
  obtain ⟨ha, rfl, _, hb, _⟩ := h₂
  have hs : 0 < 2 * Real.cosh h := mul_pos (by norm_num) (Real.cosh_pos h)
  rw [Real.log_mul hs.ne' hu.ne', Real.log_mul hs.ne' ha.ne', add_sub_add_left_eq_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _ hu ha) (Real.sqrt_nonneg _)).trans ?_
  simpa only [Real.sq_sqrt (Nat.cast_nonneg n)] using
    hy (Real.sqrt n) (u - a) u a B b hB hb

theorem ceLogMeasurable_of_continuity : ceLogMeasurableStatement := by
  intro n h
  apply Real.measurable_log.comp
  exact (show Continuous (ceSample n h) by unfold ceSample ceAverage; fun_prop).measurable

theorem ceFiberError_of_variance (hf : ceFiberStatement) (hs : ceSampleBoundsStatement)
    (ha : ceAverageIntegralStatement) (hv : ceSampleVarianceStatement)
    (hm : ceLogMeasurableStatement) (hd : ceDominateStatement)
    (hl : ceScaledLogStatement) (hi : ceIntegrateYoungStatement) :
    ceFiberErrorStatement := by
  intro n hn ν hg h
  obtain ⟨_, hU, hc, _⟩ := hf ν hg h
  obtain ⟨hB, hbe⟩ := ha n hn ν _ hg
  obtain ⟨hd₂, _, hdle⟩ := hv n hn ν h hg hU
  have hb (x : Fin n → ℝ) := (hs n hn h x).2.2.2.2
  obtain ⟨hF, hle⟩ := hd _ (ceProduct n ν) (ceLog n h) (ceAverage n ceEnvelope)
    (terminal h) (hm n h) hB (Eventually.of_forall hb)
  rw [hbe] at hle
  refine ⟨hF, ⟨integral_nonneg (fun x => (hb x).1), hle⟩, ?_⟩
  exact hi _ (ceProduct n ν) n hn (ceLog n h)
    (fun x => ceAverage n (ceU h) x - ceMean h ν) (ceAverage n ceEnvelope)
    (ceLimitLog h ν) (ceBudget ν) hF hd₂ hB hdle hbe
    (fun x => hl n h _ _ _ _ _ _ (hs n hn h x) hc)

end Parisi
