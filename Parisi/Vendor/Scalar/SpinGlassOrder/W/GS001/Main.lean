-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS001

open MeasureTheory Set
open scoped ENNReal
open SpinGlass SpinGlass.BP

noncomputable section

private lemma mix_coe (A B : OrderParameter) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    ((GRID0.mix A B θ : OrderParameter) : Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • (A : Measure (Icc (0 : ℝ) 1)) +
        ENNReal.ofReal θ • (B : Measure (Icc (0 : ℝ) 1)) := by
  unfold GRID0.mix
  exact congrArg Subtype.val (dite_eq_left h)

private lemma ae_smul_of_ae {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) (μ : Measure X)
    (p : X → Prop) (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Measure.ae_ennreal_smul_measure_eq hc]
    exact h

theorem main : SpinGlass.BP.GS.GridMixture := by
  unfold SpinGlass.BP.GS.GridMixture
  intro ν η levels hν hη
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hν1, hν2, hν3, hν4⟩ := hν
  obtain ⟨hη1, hη2, hη3, hη4⟩ := hη
  refine ⟨?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [mix_coe ν η h0]
    simp
  · apply ProbabilityMeasure.toMeasure_injective
    rw [mix_coe ν η h1]
    simp
  intro θ hθ
  refine ⟨?_, ?_⟩
  · unfold IsTrialGrid
    refine ⟨hν1, hν2, hν3, ?_⟩
    rw [mix_coe ν η hθ, ae_add_measure_iff]
    exact ⟨ae_smul_of_ae _ _ _ hν4, ae_smul_of_ae _ _ _ hη4⟩
  · intro r
    unfold cumulative
    rw [mix_coe ν η hθ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),
      ENNReal.toReal_ofReal hθ.1]

end

end SpinGlass.W.GS001
