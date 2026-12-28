-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK019

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

variable {V : Type} [Fintype V]

instance instIsProbabilityStandardGaussian : IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector SpinGlass.standardNormal
  infer_instance

lemma abs_fieldShift_le {F : (V → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (x z : V → ℝ) (s : ℝ) :
    |F (SpinGlass.BP.GK.fieldShift s x z)| ≤ |F x| + (L : ℝ) * (Real.sqrt s * ‖z‖) := by
  have h1 : dist (SpinGlass.BP.GK.fieldShift s x z) x ≤ Real.sqrt s * ‖z‖ := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    unfold SpinGlass.BP.GK.fieldShift
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    have hz : |z i| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm z i
    exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg s)
  have h2 := hF.dist_le_mul (SpinGlass.BP.GK.fieldShift s x z) x
  rw [Real.dist_eq] at h2
  have h3 : |F (SpinGlass.BP.GK.fieldShift s x z) - F x| ≤ (L : ℝ) * (Real.sqrt s * ‖z‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 L.2)
  have h4 := abs_sub_abs_le_abs_sub (F (SpinGlass.BP.GK.fieldShift s x z)) (F x)
  linarith

lemma continuous_fieldShift {V : Type} [Fintype V] (s : ℝ) (x : V → ℝ) :
    Continuous (fun z : V → ℝ ↦ SpinGlass.BP.GK.fieldShift s x z) := by
  unfold SpinGlass.BP.GK.fieldShift
  fun_prop

lemma integrable_exp_fieldShift
    (hmom : ∀ (V : Type) [Fintype V] (A : ℝ),
      Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖)) (SpinGlass.standardGaussianVector V))
    {F : (V → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {a : ℝ} (ha : 0 ≤ a)
    (s : ℝ) (x : V → ℝ) :
    Integrable (fun z ↦ Real.exp (a * F (SpinGlass.BP.GK.fieldShift s x z)))
      (SpinGlass.standardGaussianVector V) := by
  have hbase := (hmom V (a * ((L : ℝ) * Real.sqrt s))).const_mul (Real.exp (a * |F x|))
  refine hbase.mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul (hF.continuous.comp (continuous_fieldShift s x)))) ).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : a * F (SpinGlass.BP.GK.fieldShift s x z) ≤ a * (|F x| + (L : ℝ) * (Real.sqrt s * ‖z‖)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      exact (le_abs_self _).trans (abs_fieldShift_le hF x z s)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc a * F (SpinGlass.BP.GK.fieldShift s x z)
        ≤ a * (|F x| + (L : ℝ) * (Real.sqrt s * ‖z‖)) := hle
      _ = a * |F x| + a * ((L : ℝ) * Real.sqrt s) * ‖z‖ := by ring

lemma integrable_fieldShift
    (hmom : ∀ (V : Type) [Fintype V] (A : ℝ),
      Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖)) (SpinGlass.standardGaussianVector V))
    {F : (V → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (s : ℝ) (x : V → ℝ) :
    Integrable (fun z ↦ F (SpinGlass.BP.GK.fieldShift s x z)) (SpinGlass.standardGaussianVector V) := by
  have hE := hmom V 1
  have hbase : Integrable (fun z : V → ℝ ↦ |F x| + (L : ℝ) * Real.sqrt s * Real.exp (1 * ‖z‖))
      (SpinGlass.standardGaussianVector V) :=
    (integrable_const _).add (hE.const_mul _)
  refine hbase.mono' ?_ ?_
  · exact (hF.continuous.comp (continuous_fieldShift s x)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hnorm : ‖z‖ ≤ Real.exp (1 * ‖z‖) := by
      rw [one_mul]
      linarith [Real.add_one_le_exp ‖z‖]
    have hsq : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
    have hb := abs_fieldShift_le hF x z s
    have hmul : (L : ℝ) * (Real.sqrt s * ‖z‖) ≤ (L : ℝ) * Real.sqrt s * Real.exp (1 * ‖z‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hsq) hL
    linarith

lemma gridHeat_gridHeat
    (hconv : ∀ (V : Type) [Fintype V] (ρ σ : ℝ), 0 ≤ ρ → 0 ≤ σ → ∀ x : V → ℝ,
      ((SpinGlass.standardGaussianVector V).prod (SpinGlass.standardGaussianVector V)).map
          (fun z : (V → ℝ) × (V → ℝ) ↦
            SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z.1) z.2) =
        (SpinGlass.standardGaussianVector V).map (SpinGlass.BP.GK.fieldShift (ρ + σ) x))
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (x : V → ℝ) (g : (V → ℝ) → ℝ) (hg : Continuous g)
    (hint : Integrable (fun z ↦ g (SpinGlass.BP.GK.fieldShift (ρ + σ) x z))
      (SpinGlass.standardGaussianVector V)) :
    SpinGlass.gridHeat ρ (SpinGlass.gridHeat σ g) x = SpinGlass.gridHeat (ρ + σ) g x := by
  set γ := SpinGlass.standardGaussianVector V with hγ
  set φ : (V → ℝ) × (V → ℝ) → V → ℝ := fun z ↦
    SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z.1) z.2 with hφdef
  set ψ : (V → ℝ) → V → ℝ := SpinGlass.BP.GK.fieldShift (ρ + σ) x with hψdef
  have hmap : (γ.prod γ).map φ = γ.map ψ := hconv V ρ σ hρ hσ x
  have hφm : Measurable φ := by
    have : Continuous φ := by
      show Continuous (fun z : (V → ℝ) × (V → ℝ) ↦
        SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z.1) z.2)
      unfold SpinGlass.BP.GK.fieldShift
      fun_prop
    exact this.measurable
  have hψm : Measurable ψ := (continuous_fieldShift (ρ + σ) x).measurable
  have hgm : AEStronglyMeasurable g (γ.map ψ) := hg.measurable.aestronglyMeasurable
  have hgI : Integrable g (γ.map ψ) := (integrable_map_measure hgm hψm.aemeasurable).mpr hint
  have hgm' : AEStronglyMeasurable g ((γ.prod γ).map φ) := by
    rw [hmap]
    exact hgm
  have hprodI : Integrable (fun p ↦ g (φ p)) (γ.prod γ) :=
    (integrable_map_measure hgm' hφm.aemeasurable).mp (by rw [hmap]; exact hgI)
  have hprod := integral_prod (fun p ↦ g (φ p)) hprodI
  have key : ∫ z, (∫ w, g (SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z) w) ∂γ) ∂γ
      = ∫ z, g (ψ z) ∂γ := by
    calc ∫ z, (∫ w, g (SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z) w) ∂γ) ∂γ
        = ∫ p, g (φ p) ∂(γ.prod γ) := hprod.symm
      _ = ∫ y, g y ∂((γ.prod γ).map φ) := (integral_map hφm.aemeasurable hgm').symm
      _ = ∫ y, g y ∂(γ.map ψ) := by rw [hmap]
      _ = ∫ z, g (ψ z) ∂γ := integral_map hψm.aemeasurable hgm
  exact key

lemma gridHeat_exp_pos
    (hmom : ∀ (V : Type) [Fintype V] (A : ℝ),
      Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖)) (SpinGlass.standardGaussianVector V))
    {F : (V → ℝ) → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {a : ℝ} (ha : 0 ≤ a)
    (s : ℝ) (y : V → ℝ) :
    0 < SpinGlass.gridHeat s (fun w ↦ Real.exp (a * F w)) y := by
  unfold SpinGlass.gridHeat
  show 0 < ∫ z, Real.exp (a * F (SpinGlass.BP.GK.fieldShift s y z)) ∂(SpinGlass.standardGaussianVector V)
  have hI := integrable_exp_fieldShift hmom hF ha s y
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hI]
  have hsupp : Function.support (fun z : V → ℝ ↦ Real.exp (a * F (SpinGlass.BP.GK.fieldShift s y z))) = univ := by
    ext z
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  norm_num

theorem main : SpinGlass.BP.GK.SameTiltValueComposition := by
  intro hmom hconv V _ a ρ σ ha hρ hσ F L hF x
  have hmom' : ∀ (V : Type) [Fintype V] (A : ℝ),
      Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖)) (SpinGlass.standardGaussianVector V) := hmom
  have hconv' : ∀ (V : Type) [Fintype V] (ρ σ : ℝ), 0 ≤ ρ → 0 ≤ σ → ∀ x : V → ℝ,
      ((SpinGlass.standardGaussianVector V).prod (SpinGlass.standardGaussianVector V)).map
          (fun z : (V → ℝ) × (V → ℝ) ↦
            SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z.1) z.2) =
        (SpinGlass.standardGaussianVector V).map (SpinGlass.BP.GK.fieldShift (ρ + σ) x) := hconv
  have hFc : Continuous F := hF.continuous
  rcases ha.eq_or_lt with rfl | ha'
  ·
    have h0 : ∀ (ρ : ℝ) (G : (V → ℝ) → ℝ) (y : V → ℝ),
        SpinGlass.BP.GK.heatTilt 0 ρ G y = SpinGlass.gridHeat ρ G y := by
      intro ρ G y
      unfold SpinGlass.BP.GK.heatTilt
      simp only [lt_irrefl, ↓reduceIte]
    have hinner : SpinGlass.BP.GK.heatTilt 0 σ F = SpinGlass.gridHeat σ F := funext (h0 σ F)
    rw [h0 ρ, hinner, h0 (ρ + σ)]
    exact gridHeat_gridHeat hconv' hρ hσ x F hFc (integrable_fieldShift hmom' hF (ρ + σ) x)
  ·
    have hpos : ∀ y, Real.exp (a * SpinGlass.BP.GK.heatTilt a σ F y)
        = SpinGlass.gridHeat σ (fun w ↦ Real.exp (a * F w)) y := by
      intro y
      have hT : SpinGlass.BP.GK.heatTilt a σ F y
          = a⁻¹ * Real.log (SpinGlass.gridHeat σ (fun w ↦ Real.exp (a * F w)) y) := by
        unfold SpinGlass.BP.GK.heatTilt
        simp only [ha', ↓reduceIte]
      rw [hT, mul_inv_cancel_left₀ ha'.ne', Real.exp_log
        (gridHeat_exp_pos hmom' hF ha'.le σ y)]
    have hL : SpinGlass.BP.GK.heatTilt a ρ (SpinGlass.BP.GK.heatTilt a σ F) x
        = a⁻¹ * Real.log (SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * SpinGlass.BP.GK.heatTilt a σ F y)) x) := by
      unfold SpinGlass.BP.GK.heatTilt
      simp only [ha', ↓reduceIte]
    have hR : SpinGlass.BP.GK.heatTilt a (ρ + σ) F x
        = a⁻¹ * Real.log (SpinGlass.gridHeat (ρ + σ) (fun y ↦ Real.exp (a * F y)) x) := by
      unfold SpinGlass.BP.GK.heatTilt
      simp only [ha', ↓reduceIte]
    rw [hL, hR, show (fun y ↦ Real.exp (a * SpinGlass.BP.GK.heatTilt a σ F y))
        = SpinGlass.gridHeat σ (fun w ↦ Real.exp (a * F w)) from funext hpos]
    have hgc : Continuous (fun w ↦ Real.exp (a * F w)) :=
      Real.continuous_exp.comp (continuous_const.mul hFc)
    rw [gridHeat_gridHeat hconv' hρ hσ x (fun w ↦ Real.exp (a * F w)) hgc
      (integrable_exp_fieldShift hmom' hF ha'.le (ρ + σ) x)]

end

end SpinGlass.W.GK019
