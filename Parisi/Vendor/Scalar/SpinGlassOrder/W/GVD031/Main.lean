-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GVD.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GVD031

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
open SpinGlass

noncomputable section

private lemma gaussianReal_zero_eq_map_sqrt (γ : ℝ) (hγ : 0 ≤ γ) :
    gaussianReal 0 (Real.toNNReal γ) = standardNormal.map (fun z ↦ Real.sqrt γ * z) := by
  rw [standardNormal, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (by simp [Real.sq_sqrt hγ, Real.toNNReal_of_nonneg hγ])

private lemma integral_gaussianReal_zero_eq (γ : ℝ) (hγ : 0 ≤ γ) (G : ℝ → ℝ)
    (hG : Continuous G) :
    ∫ x, G x ∂gaussianReal 0 (Real.toNNReal γ) = ∫ z, G (Real.sqrt γ * z) ∂standardNormal := by
  rw [gaussianReal_zero_eq_map_sqrt γ hγ, integral_map (by fun_prop) hG.aestronglyMeasurable]

private lemma integrable_gaussianReal_zero (γ : ℝ) (hγ : 0 ≤ γ) (G : ℝ → ℝ)
    (hG : LipschitzWith 1 G) : Integrable G (gaussianReal 0 (Real.toNNReal γ)) := by
  rw [gaussianReal_zero_eq_map_sqrt γ hγ]
  refine (integrable_map_measure hG.continuous.aestronglyMeasurable (by fun_prop)).2 ?_
  have h := integrable_gaussianShift_of_lipschitzWith_one hG (Real.sqrt γ) 0
  simpa [Function.comp_def] using h

private lemma ae_bond_zero {V : Type} [Fintype V] (γ : ℝ) :
    ∀ᵐ ω ∂gridDisorderLaw (fun _ : Bond V ↦ (0 : ℝ)) γ, ∀ e : Bond V, ω (Sum.inl e) = 0 := by
  rw [ae_all_iff]
  intro e
  unfold gridDisorderLaw
  have hq := Measure.quasiMeasurePreserving_eval
    (fun i : Bond V ⊕ V ↦ gaussianReal 0 (Real.toNNReal
      (Sum.elim (fun _ : Bond V ↦ (0 : ℝ)) (fun _ : V ↦ γ) i))) (Sum.inl e)
  have hdirac : ∀ᵐ y ∂(gaussianReal 0 (Real.toNNReal
      (Sum.elim (fun _ : Bond V ↦ (0 : ℝ)) (fun _ : V ↦ γ) (Sum.inl e)))), y = 0 := by
    simp [gaussianReal_zero_var]
  exact hq.ae hdirac

theorem main : SpinGlass.BP.GVD.ZeroBondEndpoint := by
  intro hFactor V _ hcard c γ hc hγ ν levels
  have hG : LipschitzWith 1 (gridValue c ν levels) := lipschitzWith_one_gridValue c ν levels
  have hGc : Continuous (gridValue c ν levels) := hG.continuous

  have hae : ∀ᵐ ω ∂gridDisorderLaw (fun _ : Bond V ↦ (0 : ℝ)) γ,
      finiteGridValue (fun e : Bond V ↦ ω (Sum.inl e)) c ν levels (fun i ↦ fieldValue ω i)
        = ∑ i : V, gridValue c ν levels (ω (Sum.inr i)) := by
    filter_upwards [ae_bond_zero (V := V) γ] with ω hω
    have hb : (fun e : Bond V ↦ ω (Sum.inl e)) = fun _ ↦ (0 : ℝ) := funext fun e ↦ hω e
    rw [hb]
    exact hFactor V c hc ν levels _

  have hint : ∀ i : V, Integrable (fun ω : Disorder V ↦ gridValue c ν levels (ω (Sum.inr i)))
      (gridDisorderLaw (fun _ : Bond V ↦ (0 : ℝ)) γ) := by
    intro i
    unfold gridDisorderLaw
    exact integrable_comp_eval (i := Sum.inr i)
      (integrable_gaussianReal_zero γ hγ _ hG)
  have hmeasure : ∀ i : V, ∫ ω, gridValue c ν levels (ω (Sum.inr i))
      ∂gridDisorderLaw (fun _ : Bond V ↦ (0 : ℝ)) γ =
        ∫ z, gridValue c ν levels (Real.sqrt γ * z) ∂standardNormal := by
    intro i
    unfold gridDisorderLaw
    rw [integral_comp_eval (i := Sum.inr i) hGc.aestronglyMeasurable]
    exact integral_gaussianReal_zero_eq γ hγ _ hGc
  have hsum : ∫ ω, finiteGridValue (fun e : Bond V ↦ ω (Sum.inl e)) c ν levels
      (fun i ↦ fieldValue ω i) ∂gridDisorderLaw (fun _ : Bond V ↦ (0 : ℝ)) γ =
        (Fintype.card V : ℝ) * ∫ z, gridValue c ν levels (Real.sqrt γ * z) ∂standardNormal := by
    rw [integral_congr_ae hae, integral_finsetSum _ (fun i _ ↦ hint i)]
    simp only [hmeasure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard' : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  unfold finiteGridTrial gridFunctional
  rw [hsum, mul_div_cancel_left₀ _ hcard']

end

end SpinGlass.W.GVD031
