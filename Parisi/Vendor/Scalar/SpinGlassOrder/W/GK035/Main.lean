-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK035

open MeasureTheory Set
open scoped ENNReal

private lemma mix_coe (A B : SpinGlass.OrderParameter) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    ((SpinGlass.BP.GRID0.mix A B θ : SpinGlass.OrderParameter) :
        Measure (Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - θ) • (A : Measure (Icc (0 : ℝ) 1)) +
        ENNReal.ofReal θ • (B : Measure (Icc (0 : ℝ) 1)) := by
  unfold SpinGlass.BP.GRID0.mix
  exact congrArg Subtype.val (dite_eq_left h)

private lemma ae_smul_of_ae {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) (μ : Measure X)
    (p : X → Prop) (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Measure.ae_ennreal_smul_measure_eq hc]
    exact h

theorem main : SpinGlass.BP.GK.MixtureGridSupport := by
  unfold SpinGlass.BP.GK.MixtureGridSupport
  intro ν η levels hν hη θ hθ
  obtain ⟨h0, hl, hp, hνae⟩ := hν
  obtain ⟨_, _, _, hηae⟩ := hη
  refine ⟨h0, hl, hp, ?_⟩
  rw [mix_coe ν η hθ, ae_add_measure_iff]
  exact ⟨ae_smul_of_ae _ _ _ hνae, ae_smul_of_ae _ _ _ hηae⟩

end SpinGlass.W.GK035
