-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.Close.ADAPT
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz
public import Parisi.Vendor.Scalar.SKMB.Paper.ParisiHJB
public import Parisi.Vendor.Scalar.SKMB.Paper.JTVariational

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN001

open MeasureTheory Set
open Filter
open scoped ENNReal

noncomputable section

theorem potential_fixedFieldGridExtension (t : ℝ) (ht : 0 < t) :
    SpinGlass.IsFixedFieldGridExtension t
      (fun η x ↦ Real.log 2 + Paper.parisiPotential (Real.sqrt t)
        (η : Paper.ParisiMeasure) (0, x)) := by
  have hWeak := SpinGlass.W.ADAPT001.main
  have hSupport := SpinGlass.W.ADAPT002.main
  have hCDF := SpinGlass.W.ADAPT003.main
  have hShift := SpinGlass.W.ADAPT004.main
  have hRecursion := SpinGlass.W.ADAPT005.main
  refine ⟨fun x ↦ continuous_const.add (hWeak (Real.sqrt t) x), ?_⟩
  intro η levels hGrid x
  have hβ : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hFinite := hSupport η levels hGrid
  let V' (q x : ℝ) := Real.log 2 + Paper.parisiPotential (Real.sqrt t)
    (η : Paper.ParisiMeasure) (q, x)
  have hValue := hRecursion t ht.le η levels V' hGrid ?_ ?_
  · exact congrFun hValue x
  · intro y
    change Real.log 2 + Paper.parisiPotential (Real.sqrt t) η (1, y) = _
    rw [Paper.parisiPotential_terminal, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (Real.cosh_pos y).ne']
  · intro earlier q r tail hLevels hq hqr hr
    have hCellGrid : SpinGlass.IsTrialGrid η (earlier ++ q :: r :: tail) := by
      rw [hLevels]
      exact hGrid
    let f : ℝ → ℝ := fun y ↦ Paper.parisiPotential (Real.sqrt t) η (r, y)
    have hGrowth : ColeHopfFoundation.ProbabilityTheory.HasLinearGrowth f :=
      FRSB.parisiPotential_hasLinearGrowth (Real.sqrt t) η r ⟨hq.trans hqr.le, hr⟩
    have hMeasurable : Measurable f :=
      ((Paper.continuous_parisiPotential (Real.sqrt t) η).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hMass : 0 ≤ SpinGlass.cumulative η q := Paper.parisiCDF_nonneg η q
    funext y
    have hCell := FRSB.parisiPotential_coleHopf_of_finite_support (Real.sqrt t) hβ η
      hFinite hq hqr hr (hCDF η earlier q r tail hCellGrid) y
    rw [Real.sq_sqrt ht.le] at hCell
    change Real.log 2 + Paper.parisiPotential (Real.sqrt t) η (q, y) =
      SpinGlass.scalarGaussianTilt (SpinGlass.cumulative η q)
        (t * (r - q)).toNNReal (fun z ↦ Real.log 2 + f z) y
    rw [hShift _ _ f hMass hGrowth hMeasurable y]
    exact congrArg (Real.log 2 + ·) hCell

private theorem gridMix_eq_paperMix (μ ν : SpinGlass.OrderParameter) (θ : ℝ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    SpinGlass.BP.GRID0.mix μ ν θ =
      Paper.parisiMix (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) θ := by
  by_cases h : θ ∈ Icc (0 : ℝ) 1
  · simp [SpinGlass.BP.GRID0.mix, Paper.parisiMix, h]
    rfl
  · exact (h hθ).elim

private theorem gridMix_assoc (μ ν : SpinGlass.OrderParameter)
    {x y a b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hbI : b ∈ Icc (0 : ℝ) 1) (hab : a + b = 1)
    (hz : a * x + b * y ∈ Icc (0 : ℝ) 1) :
    SpinGlass.BP.GRID0.mix (SpinGlass.BP.GRID0.mix μ ν x)
      (SpinGlass.BP.GRID0.mix μ ν y) b =
        SpinGlass.BP.GRID0.mix μ ν (a * x + b * y) := by
  have hmix (ρ σ : SpinGlass.OrderParameter) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ((SpinGlass.BP.GRID0.mix ρ σ θ : SpinGlass.OrderParameter) :
          Measure (Set.Icc (0 : ℝ) 1)) =
        ENNReal.ofReal (1 - θ) • (ρ : Measure (Set.Icc (0 : ℝ) 1)) +
          ENNReal.ofReal θ • (σ : Measure (Set.Icc (0 : ℝ) 1)) := by
    unfold SpinGlass.BP.GRID0.mix
    exact congrArg Subtype.val (dite_eq_left hθ)
  let c₀₀ : ℝ≥0∞ := ENNReal.ofReal (1 - b) * ENNReal.ofReal (1 - x)
  let c₀₁ : ℝ≥0∞ := ENNReal.ofReal (1 - b) * ENNReal.ofReal x
  let c₁₀ : ℝ≥0∞ := ENNReal.ofReal b * ENNReal.ofReal (1 - y)
  let c₁₁ : ℝ≥0∞ := ENNReal.ofReal b * ENNReal.ofReal y
  have hμ : c₀₀ + c₁₀ = ENNReal.ofReal (1 - (a * x + b * y)) := by
    dsimp [c₀₀, c₁₀]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hbI.2),
      ← ENNReal.ofReal_mul hbI.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hbI.2) (sub_nonneg.mpr hx.2))
        (mul_nonneg hbI.1 (sub_nonneg.mpr hy.2))]
    congr 1
    have hab' : a = 1 - b := by linarith [hab]
    rw [hab']
    ring
  have hν : c₀₁ + c₁₁ = ENNReal.ofReal (a * x + b * y) := by
    dsimp [c₀₁, c₁₁]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hbI.2), ← ENNReal.ofReal_mul hbI.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hbI.2) hx.1) (mul_nonneg hbI.1 hy.1)]
    congr 1
    have hab' : a = 1 - b := by linarith [hab]
    rw [hab']
  apply ProbabilityMeasure.toMeasure_injective
  rw [hmix _ _ hbI, hmix μ ν hx, hmix μ ν hy, hmix μ ν hz]
  rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
  change c₀₀ • (μ : Measure (Set.Icc (0 : ℝ) 1)) +
      c₀₁ • (ν : Measure (Set.Icc (0 : ℝ) 1)) +
        (c₁₀ • (μ : Measure (Set.Icc (0 : ℝ) 1)) +
          c₁₁ • (ν : Measure (Set.Icc (0 : ℝ) 1))) =
      ENNReal.ofReal (1 - (a * x + b * y)) • (μ : Measure (Set.Icc (0 : ℝ) 1)) +
        ENNReal.ofReal (a * x + b * y) • (ν : Measure (Set.Icc (0 : ℝ) 1))
  calc
    _ = (c₀₀ • (μ : Measure (Set.Icc (0 : ℝ) 1)) +
          c₁₀ • (μ : Measure (Set.Icc (0 : ℝ) 1))) +
        (c₀₁ • (ν : Measure (Set.Icc (0 : ℝ) 1)) +
          c₁₁ • (ν : Measure (Set.Icc (0 : ℝ) 1))) := by abel
    _ = (c₀₀ + c₁₀) • (μ : Measure (Set.Icc (0 : ℝ) 1)) +
        (c₀₁ + c₁₁) • (ν : Measure (Set.Icc (0 : ℝ) 1)) := by
          rw [← add_smul, ← add_smul]
    _ = _ := by rw [hμ, hν]

private theorem functional_mix_le {t γ : ℝ} {Φ : SpinGlass.OrderParameter → ℝ}
    (ht : 0 < t) (hγ : 0 ≤ γ) (hΦ : SpinGlass.IsParisiFunctional t γ Φ)
    (hGrid : SpinGlass.ScalarGridResults t
      (fun η x ↦ Real.log 2 + Paper.parisiPotential (Real.sqrt t)
        (η : Paper.ParisiMeasure) (0, x)))
    (μ ν : SpinGlass.OrderParameter) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Φ (SpinGlass.BP.GRID0.mix μ ν θ) ≤ (1 - θ) * Φ μ + θ * Φ ν := by
  let ηθ := SpinGlass.BP.GRID0.mix μ ν θ
  let U := fun η x ↦ Real.log 2 + Paper.parisiPotential (Real.sqrt t)
    (η : Paper.ParisiMeasure) (0, x)
  have hI (η : SpinGlass.OrderParameter) :
      Integrable (fun z ↦ U η (Real.sqrt γ * z)) standardNormal := hGrid.integrable γ η
  have hPoint (z : ℝ) : U ηθ (Real.sqrt γ * z) ≤
      (1 - θ) * U μ (Real.sqrt γ * z) + θ * U ν (Real.sqrt γ * z) := by
    change Real.log 2 + Paper.parisiPotential (Real.sqrt t)
        (ηθ : Paper.ParisiMeasure) (0, Real.sqrt γ * z) ≤ _
    rw [show ηθ = Paper.parisiMix (μ : Paper.ParisiMeasure)
      (ν : Paper.ParisiMeasure) θ from gridMix_eq_paperMix μ ν θ hθ]
    have hp := Paper.parisiPotential_initial_mix_le (Real.sqrt t) (Real.sqrt γ * z)
      (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) θ hθ
    have hsum : (1 - θ) + θ = 1 := by ring
    dsimp [U]
    nlinarith
  have hPotential :
      (∫ z, U ηθ (Real.sqrt γ * z) ∂standardNormal) ≤
        (1 - θ) * (∫ z, U μ (Real.sqrt γ * z) ∂standardNormal) +
          θ * (∫ z, U ν (Real.sqrt γ * z) ∂standardNormal) := by
    have hIμ : Integrable (fun z ↦ (1 - θ) * U μ (Real.sqrt γ * z)) standardNormal :=
      (hI μ).const_mul (1 - θ)
    have hIν : Integrable (fun z ↦ θ * U ν (Real.sqrt γ * z)) standardNormal :=
      (hI ν).const_mul θ
    calc
      _ ≤ ∫ z, ((1 - θ) * U μ (Real.sqrt γ * z) +
          θ * U ν (Real.sqrt γ * z)) ∂standardNormal :=
        integral_mono (hI ηθ) (hIμ.add hIν)
          (fun z ↦ hPoint z)
      _ = _ := by
        rw [integral_add hIμ hIν, integral_const_mul, integral_const_mul]
  have hMoment : SpinGlass.overlapMoment ηθ 2 =
      (1 - θ) * SpinGlass.overlapMoment μ 2 + θ * SpinGlass.overlapMoment ν 2 := by
    have hp := Paper.integral_parisiMix
      (G := fun q : Set.Icc (0 : ℝ) 1 ↦ (q : ℝ) ^ 2)
      (continuous_subtype_val.pow 2) (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) θ hθ
    rw [← gridMix_eq_paperMix μ ν θ hθ] at hp
    simpa [SpinGlass.overlapMoment] using hp
  have hηθ := hGrid.average γ Φ hγ hΦ ηθ
  have hμ := hGrid.average γ Φ hγ hΦ μ
  have hν := hGrid.average γ Φ hγ hΦ ν
  rw [hηθ, hμ, hν]
  dsimp [U] at hPotential
  nlinarith [hPotential, hMoment]

theorem main : SpinGlass.BP.CHEN.ParisiMixtureConvex := by
  intro t γ ht hγ Φ hΦ μ ν
  let U : SpinGlass.OrderParameter → ℝ → ℝ := fun η x ↦ Real.log 2 +
    Paper.parisiPotential (Real.sqrt t) (η : Paper.ParisiMeasure) (0, x)
  have hU : SpinGlass.IsFixedFieldGridExtension t U := by
    have h := potential_fixedFieldGridExtension t ht
    exact h
  have hGrid := SpinGlass.scalarGridConstruction_of_extension hU |>.toResults
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hsum : a + b = 1 := hab
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · calc
        a * x + b * y ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by rw [mul_one, mul_one, ← hsum]
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith [ha, hsum]⟩
  have hseg := functional_mix_le ht hγ hΦ hGrid
    (SpinGlass.BP.GRID0.mix μ ν x) (SpinGlass.BP.GRID0.mix μ ν y) hbI
  have hAssoc := gridMix_assoc μ ν hx hy hbI hab hz
  have hMixArg : SpinGlass.BP.GRID0.mix μ ν (a • x + b • y) =
      SpinGlass.BP.GRID0.mix (SpinGlass.BP.GRID0.mix μ ν x)
        (SpinGlass.BP.GRID0.mix μ ν y) b := by
    calc
      _ = SpinGlass.BP.GRID0.mix μ ν (a * x + b * y) := by
        simp only [smul_eq_mul]
      _ = _ := hAssoc.symm
  calc
    Φ (SpinGlass.BP.GRID0.mix μ ν (a • x + b • y)) =
        Φ (SpinGlass.BP.GRID0.mix (SpinGlass.BP.GRID0.mix μ ν x)
          (SpinGlass.BP.GRID0.mix μ ν y) b) := congrArg Φ hMixArg
    _ ≤ (1 - b) * Φ (SpinGlass.BP.GRID0.mix μ ν x) +
        b * Φ (SpinGlass.BP.GRID0.mix μ ν y) := hseg
    _ = a • Φ (SpinGlass.BP.GRID0.mix μ ν x) +
        b • Φ (SpinGlass.BP.GRID0.mix μ ν y) := by
          rw [show 1 - b = a by linarith [hab], smul_eq_mul, smul_eq_mul]

end
end SpinGlass.W.CHEN001
