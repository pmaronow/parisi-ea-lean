-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.WIT001

open MeasureTheory Set
open scoped ENNReal
open SpinGlass SpinGlass.BP

noncomputable section

private lemma ae_smul_of_ae {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) (μ : Measure X)
    (p : X → Prop) (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Measure.ae_ennreal_smul_measure_eq hc]
    exact h

private lemma mix_coe (A B : OrderParameter) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    ((GRID0.mix A B θ : OrderParameter) : Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • (A : Measure (Icc (0 : ℝ) 1)) +
        ENNReal.ofReal θ • (B : Measure (Icc (0 : ℝ) 1)) := by
  unfold GRID0.mix
  exact congrArg Subtype.val (dite_eq_left h)

private lemma orderDirac_coe (q : Icc (0 : ℝ) 1) :
    ((orderDirac q : OrderParameter) : Measure (Icc (0 : ℝ) 1)) = Measure.dirac q := by
  unfold orderDirac
  simp

private lemma mix_dirac_coe {q r : Icc (0 : ℝ) 1} {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    ((GRID0.mix (orderDirac q) (orderDirac r) θ : OrderParameter) :
        Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • Measure.dirac q + ENNReal.ofReal θ • Measure.dirac r := by
  rw [mix_coe _ _ h, orderDirac_coe, orderDirac_coe]

private lemma cumulative_dirac_mix {q r : Icc (0 : ℝ) 1} {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    cumulative (GRID0.mix (orderDirac q) (orderDirac r) θ) x =
      (1 - θ) * (if (q : ℝ) ≤ x then 1 else 0) + θ * (if (r : ℝ) ≤ x then 1 else 0) := by
  have hS : MeasurableSet {y : Icc (0 : ℝ) 1 | (y : ℝ) ≤ x} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have h1 : (0 : ℝ) ≤ 1 - θ := sub_nonneg.mpr h.2
  have h0 : (0 : ℝ) ≤ θ := h.1
  unfold cumulative
  rw [mix_dirac_coe h, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases hq : (q : ℝ) ≤ x <;> by_cases hr : (r : ℝ) ≤ x <;>
    simp [hq, hr, ENNReal.toReal_add, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_ofReal h1]

private lemma integrable_pow_dirac (a : Icc (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun y : Icc (0 : ℝ) 1 => (y : ℝ) ^ k) (Measure.dirac a) :=
  (continuous_subtype_val.pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma moment_dirac_mix {q r : Icc (0 : ℝ) 1} {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    overlapMoment (GRID0.mix (orderDirac q) (orderDirac r) θ) 2 =
      (1 - θ) * (q : ℝ) ^ 2 + θ * (r : ℝ) ^ 2 := by
  have h1 : (0 : ℝ) ≤ 1 - θ := sub_nonneg.mpr h.2
  have h0 : (0 : ℝ) ≤ θ := h.1
  unfold overlapMoment
  rw [mix_dirac_coe h,
    integral_add_measure ((integrable_pow_dirac q 2).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_pow_dirac r 2).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1]

private lemma ae_dirac_mem {levels : List ℝ} {a : Icc (0 : ℝ) 1} (ha : (a : ℝ) ∈ levels) :
    ∀ᵐ x : Icc (0 : ℝ) 1 ∂(Measure.dirac a), ((x : Icc (0 : ℝ) 1) : ℝ) ∈ levels := by
  refine (ae_dirac_iff ?_).2 ha
  exact (List.finite_toSet levels).measurableSet.preimage measurable_subtype_coe

private lemma ae_mix_mem {q r : Icc (0 : ℝ) 1} {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1)
    {levels : List ℝ} (hq : (q : ℝ) ∈ levels) (hr : (r : ℝ) ∈ levels) :
    ∀ᵐ x : Icc (0 : ℝ) 1 ∂((GRID0.mix (orderDirac q) (orderDirac r) θ : OrderParameter) :
      Measure (Icc (0 : ℝ) 1)), ((x : Icc (0 : ℝ) 1) : ℝ) ∈ levels := by
  rw [mix_dirac_coe h, ae_add_measure_iff]
  exact ⟨ae_smul_of_ae _ _ _ (ae_dirac_mem hq), ae_smul_of_ae _ _ _ (ae_dirac_mem hr)⟩

theorem main : SpinGlass.BP.WIT.DiracMixtureGridData := by
  unfold SpinGlass.BP.WIT.DiracMixtureGridData
  intro q r
  refine ⟨?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [mix_dirac_coe (θ := 0) ⟨le_rfl, zero_le_one⟩, orderDirac_coe]
    simp
  · intro θ hθ
    refine ⟨cumulative_dirac_mix hθ, moment_dirac_mix hθ, ?_⟩
    intro levels hlev hq hr
    unfold GRID0.IsGrid at hlev
    unfold IsTrialGrid
    exact ⟨hlev.1, hlev.2.1, hlev.2.2, ae_mix_mem hθ hq hr⟩

end

end SpinGlass.W.WIT001
