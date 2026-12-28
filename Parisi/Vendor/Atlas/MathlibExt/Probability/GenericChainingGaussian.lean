-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Parisi.Vendor.Atlas.MathlibExt.Probability.GenericChaining
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace MathlibExt.Probability.GenericChaining

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def canonicalDist {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : T → Ω → ℝ) (s t : T) : ℝ≥0∞ :=
  eLpNorm (fun ω => X s ω - X t ω) 2 P

theorem canonicalDist_eq_ofReal_sqrt {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} {s t : T} (h : MemLp (fun ω => X s ω - X t ω) 2 P) :
    canonicalDist P X s t = ENNReal.ofReal (Real.sqrt (∫ ω, (X s ω - X t ω) ^ 2 ∂P)) := by
  rw [canonicalDist, h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    Real.sqrt_eq_rpow]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

theorem gaussianReal_abs_tail (v : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 v).real {y : ℝ | u ≤ |y|} ≤ 2 * Real.exp (-u ^ 2 / (2 * v)) := by
  have hmgf : HasSubgaussianMGF (fun y : ℝ => y) v (gaussianReal 0 v) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by simp [mgf_fun_id_gaussianReal]⟩
  have h1 := hmgf.measure_ge_le hu
  have h2 := hmgf.neg.measure_ge_le hu
  have hsub : {y : ℝ | u ≤ |y|} ⊆ {y | u ≤ y} ∪ {y | u ≤ (-fun y : ℝ => y) y} := by
    intro y h
    rcases le_abs'.mp (show u ≤ |y| from h) with h | h
    · right; change u ≤ -y; linarith
    · left; exact h
  calc (gaussianReal 0 v).real {y : ℝ | u ≤ |y|}
      ≤ (gaussianReal 0 v).real ({y | u ≤ y} ∪ {y | u ≤ (-fun y : ℝ => y) y}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-u ^ 2 / (2 * v)) := by linarith

theorem measureReal_abs_sub_ge_le_of_isGaussian {Ω T : Type*} [MeasurableSpace Ω] [Finite T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : T → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hG : IsGaussian (P.map fun ω t => X t ω)) (hint : ∀ t, Integrable (X t) P)
    (hcen : ∀ t, ∫ ω, X t ω ∂P = 0) (s t : T) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |X s ω - X t ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * ∫ ω, (X s ω - X t ω) ^ 2 ∂P)) := by
  set Y : Ω → T → ℝ := fun ω t => X t ω
  have hY : Measurable Y := Measurable.of_eval hX
  set L : StrongDual ℝ (T → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) s -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) t
  have hLY : ∀ ω, L (Y ω) = X s ω - X t ω := fun ω => by simp [L, Y]
  have hmap := hG.map_eq_gaussianReal L
  have hS : MeasurableSet {y : ℝ | u ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hset : P.real {ω | u ≤ |X s ω - X t ω|} =
      ((P.map Y).map L).real {y : ℝ | u ≤ |y|} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply L.continuous.measurable hS,
      Measure.map_apply hY (L.continuous.measurable hS)]
    rfl
  have hmean : (P.map Y)[L] = 0 := by
    rw [integral_map hY.aemeasurable L.continuous.aestronglyMeasurable]
    simp only [hLY]
    rw [integral_sub (hint s) (hint t), hcen, hcen, sub_zero]
  have hvar : Var[L; P.map Y] = ∫ ω, (X s ω - X t ω) ^ 2 ∂P := by
    rw [variance_map L.continuous.measurable.aemeasurable hY.aemeasurable,
      variance_eq_integral (L.continuous.measurable.comp hY).aemeasurable]
    have h0 : P[⇑L ∘ Y] = 0 := by
      rw [← hmean, integral_map hY.aemeasurable L.continuous.aestronglyMeasurable]; rfl
    rw [h0]
    simp only [sub_zero, Function.comp_apply, hLY]
  rw [hset, hmap, hmean, hvar]
  have htail := gaussianReal_abs_tail (∫ ω, (X s ω - X t ω) ^ 2 ∂P).toNNReal hu.le
  rwa [Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)] at htail

theorem integral_iSup_le_gammaTwo_of_isGaussian {Ω T : Type*} [MeasurableSpace Ω]
    [MetricSpace T] [Finite T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : T → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hG : IsGaussian (P.map fun ω t => X t ω))
    (hcen : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hdist : ∀ s t, dist s t = Real.sqrt (∫ ω, (X s ω - X t ω) ^ 2 ∂P)) :
    ENNReal.ofReal (∫ ω, ⨆ t, X t ω ∂P) ≤ 10 * gammaFunctional 2 (edist : T → T → ℝ≥0∞) := by
  have := Fintype.ofFinite T
  have hY : Measurable fun ω (t : T) => X t ω := Measurable.of_eval hX
  have hint : ∀ t, Integrable (X t) P := fun t => by
    set Lt : StrongDual ℝ (T → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) t
    have h := IsGaussian.integrable_dual (P.map fun ω t => X t ω) Lt
    exact (integrable_map_measure Lt.continuous.aestronglyMeasurable hY.aemeasurable).mp h
  refine integral_iSup_le_gammaTwo P X hX hint hcen fun s t u hu => ?_
  have h := measureReal_abs_sub_ge_le_of_isGaussian P X hX hG hint hcen s t hu
  rwa [hdist, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]

theorem edist_eq_canonicalDist {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T] (P : Measure Ω)
    (X : T → Ω → ℝ) (hX2 : ∀ s t, MemLp (fun ω => X s ω - X t ω) 2 P)
    (hdist : ∀ s t, dist s t = Real.sqrt (∫ ω, (X s ω - X t ω) ^ 2 ∂P)) :
    (edist : T → T → ℝ≥0∞) = canonicalDist P X := by
  funext s t
  rw [edist_dist, hdist, canonicalDist_eq_ofReal_sqrt (hX2 s t)]

theorem memLp_sub_of_isGaussian {Ω T : Type*} [MeasurableSpace Ω] [Finite T] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : T → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hG : IsGaussian (P.map fun ω t => X t ω)) (s t : T) :
    MemLp (fun ω => X s ω - X t ω) 2 P := by
  have := Fintype.ofFinite T
  set Y : Ω → T → ℝ := fun ω t => X t ω
  have hY : Measurable Y := Measurable.of_eval hX
  set L : StrongDual ℝ (T → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) s -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) t
  have h := IsGaussian.memLp_dual (P.map Y) L 2 (by simp)
  exact (memLp_map_measure_iff L.continuous.aestronglyMeasurable hY.aemeasurable).mp h

theorem integral_iSup_le_gammaTwo_canonicalDist {Ω T : Type*} [MeasurableSpace Ω]
    [MetricSpace T] [Finite T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : T → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hG : IsGaussian (P.map fun ω t => X t ω))
    (hcen : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hdist : ∀ s t, dist s t = Real.sqrt (∫ ω, (X s ω - X t ω) ^ 2 ∂P)) :
    ENNReal.ofReal (∫ ω, ⨆ t, X t ω ∂P) ≤ 10 * gammaFunctional 2 (canonicalDist P X) := by
  rw [← edist_eq_canonicalDist P X (memLp_sub_of_isGaussian P X hX hG) hdist]
  exact integral_iSup_le_gammaTwo_of_isGaussian P X hX hG hcen hdist

end MathlibExt.Probability.GenericChaining
