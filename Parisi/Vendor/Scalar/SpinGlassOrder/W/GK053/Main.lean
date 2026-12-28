-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK053.Slice

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK053

open SpinGlass.BP SpinGlass.BP.GRID0 SpinGlass.BP.GK Set Filter MeasureTheory
open scoped BigOperators Classical ContDiff

noncomputable section

theorem mix_self_zero (ν : OrderParameter) : GRID0.mix ν ν 0 = ν := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simp only [GRID0.mix, h0, ↓reduceDIte]
  apply Subtype.ext
  simp

theorem gridHeat_pos_of {V : Type} [Fintype V] {E : (V → ℝ) → ℝ} (hE : ∀ y, 0 < E y) (ρ : ℝ)
    (x : V → ℝ) (hint : Integrable (fun z ↦ E (fun i ↦ x i + Real.sqrt ρ * z i))
      (standardGaussianVector V)) : 0 < gridHeat ρ E x := by
  have hprob : IsProbabilityMeasure (standardGaussianVector V) := by
    unfold standardGaussianVector standardNormal
    infer_instance
  unfold gridHeat
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hE _).le) hint]
  have hsupp : Function.support (fun z : V → ℝ ↦ E (fun i ↦ x i + Real.sqrt ρ * z i)) = univ := by
    ext z
    simp [(hE _).ne']
  rw [hsupp, measure_univ]
  exact one_pos

theorem potential_bounds {V : Type} [Fintype V] (p : GRID0.Trial V) {l u : ℝ} (hlu : l < u)
    (hreg : CellMixtureRegularity p p.law l u) (b : Bond V → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ContDiff ℝ 2 (p.potential b u) ∧
      (∀ y, ‖fderiv ℝ (p.potential b u) y‖ ≤ B) ∧
      (∀ y i j, |fieldHessian (p.potential b u) y i j| ≤ B) := by
  obtain ⟨B1, hB1⟩ := hreg.2 1 (by norm_num)
  obtain ⟨B2, hB2⟩ := hreg.2 2 (by norm_num)
  have hsub : UniqueDiffOn ℝ (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V)))) :=
    (uniqueDiffOn_Icc hlu).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  let c0 : ℝ × ℝ × Coefficients V := (u, (0, (b, 0)))
  let L : (V → ℝ) →L[ℝ] (ℝ × ℝ × Coefficients V) :=
    ContinuousLinearMap.prod (0 : (V → ℝ) →L[ℝ] ℝ)
      (ContinuousLinearMap.prod (0 : (V → ℝ) →L[ℝ] ℝ)
        (ContinuousLinearMap.prod (0 : (V → ℝ) →L[ℝ] (Bond V → ℝ))
          (ContinuousLinearMap.id ℝ (V → ℝ))))
  have hL : ∀ v, ‖L v‖ ≤ ‖v‖ := by
    intro v
    simp [L, Prod.norm_def]
  have hmaps : ∀ y, c0 + L y ∈ Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (Coefficients V))) := by
    intro y
    have hc : c0 + L y = (u, (0, (b, y))) := by simp [c0, L]
    rw [hc]
    refine ⟨⟨?_, ?_⟩, ⟨⟨le_rfl, zero_le_one⟩, trivial⟩⟩
    · exact le_of_lt hlu
    · exact le_rfl
  obtain ⟨hcd, hD, hH⟩ := slice_bounds
    (Φ := fun z : ℝ × ℝ × Coefficients V ↦
      ({ p with law := GRID0.mix p.law p.law z.2.1 } : GRID0.Trial V).potential z.2.2.1 z.1 z.2.2.2)
    hreg.1 hsub (fun z hz ↦ hB1 z hz) (fun z hz ↦ hB2 z hz) c0 L hL hmaps
  have hfun : (fun y ↦ (fun z : ℝ × ℝ × Coefficients V ↦
      ({ p with law := GRID0.mix p.law p.law z.2.1 } : GRID0.Trial V).potential z.2.2.1 z.1
        z.2.2.2) (c0 + L y)) = p.potential b u := by
    funext y
    have hc : c0 + L y = (u, (0, (b, y))) := by simp [c0, L]
    simp only [hc, mix_self_zero]
  rw [hfun] at hcd hD hH
  have hB0 : 0 ≤ B1 := (norm_nonneg _).trans (hD 0)
  refine ⟨max B1 B2, le_max_of_le_left hB0, hcd, fun y ↦ (hD y).trans (le_max_left _ _),
    fun y i j ↦ (hH y i j).trans (le_max_right _ _)⟩

theorem main : SpinGlass.BP.GK.BackwardCellEquation := by
  unfold SpinGlass.BP.GK.BackwardCellEquation
  intro hGEM hHSL hHGD V _ p hp l u hcell hpot hreg
  have hlu : l < u := hcell.2.1
  have hc : 0 ≤ p.variances.2.1 := hp.2.1.2.1
  have ha0 : 0 ≤ cumulative p.law l := ENNReal.toReal_nonneg
  unfold SpinGlass.BP.GK.BackwardHeatOnCell
  intro r hr b x
  obtain ⟨B, hB0, hFcd, hFD, hFH⟩ := potential_bounds p hlu hreg b
  have hF : IsHeatTest (p.potential b u) := isHeatTest_of_bounds hFcd hB0 hFD hFH
  have hρ : ∀ v ∈ Icc l u, 0 ≤ p.variances.2.1 * (u - v) := fun v hv ↦
    mul_nonneg hc (sub_nonneg.2 hv.2)
  have hgd : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ p.variances.2.1 * (u - w)) (-p.variances.2.1) v := by
    intro v
    simpa using ((hasDerivAt_id v).const_sub u).const_mul p.variances.2.1
  have hpot' : ∀ v ∈ Icc l u, p.potential b v =
      fun y ↦ heatTilt (cumulative p.law l) (p.variances.2.1 * (u - v)) (p.potential b u) y :=
    fun v hv ↦ funext fun y ↦ hpot v hv b y
  by_cases ha : 0 < cumulative p.law l
  ·
    set a := cumulative p.law l with ha_def
    have ha_ne : a ≠ 0 := ha.ne'
    have hE : IsHeatTest (fun y ↦ Real.exp (a * p.potential b u y)) :=
      isHeatTest_exp hFcd hB0 hFD hFH a
    have hGpos : ∀ ρ : ℝ, 0 ≤ ρ → ∀ y, 0 < gridHeat ρ (fun y ↦ Real.exp (a * p.potential b u y)) y :=
      fun ρ hρ' y ↦ gridHeat_pos_of (E := fun y ↦ Real.exp (a * p.potential b u y))
        (fun z ↦ Real.exp_pos _) ρ y
        ((hHGD V _ hE y ρ hρ').1)
    have hG : ∀ ρ : ℝ, 0 ≤ ρ → ContDiff ℝ 2 (gridHeat ρ (fun y ↦ Real.exp (a * p.potential b u y))) ∧
        ∀ y, fieldLaplacian (gridHeat ρ (fun y ↦ Real.exp (a * p.potential b u y))) y =
          gridHeat ρ (fieldLaplacian (fun y ↦ Real.exp (a * p.potential b u y))) y :=
      fun ρ hρ' ↦ hHSL hGEM V _ hE ρ hρ'
    have hval : ∀ v ∈ Icc l u, p.potential b v = fun y ↦
        a⁻¹ * Real.log (gridHeat (p.variances.2.1 * (u - v))
          (fun y ↦ Real.exp (a * p.potential b u y)) y) := by
      intro v hv
      rw [hpot' v hv]
      funext y
      simp only [heatTilt, ha, ↓reduceIte]
    have hGd : ∀ v ∈ Icc l u, HasDerivWithinAt
        (fun w ↦ gridHeat (p.variances.2.1 * (u - w)) (fun y ↦ Real.exp (a * p.potential b u y)) x)
        (gridHeat (p.variances.2.1 * (u - v))
          (fieldLaplacian (fun y ↦ Real.exp (a * p.potential b u y))) x / 2 * (-p.variances.2.1))
        (Icc l u) v := by
      intro v hv
      have h1 := (hHGD V _ hE x _ (hρ v hv)).2.2
      exact h1.comp v (hgd v).hasDerivWithinAt (fun w hw ↦ hρ w hw)
    have hrate : backwardRate p b a r x = a⁻¹ *
        ((gridHeat (p.variances.2.1 * (u - r))
          (fieldLaplacian (fun y ↦ Real.exp (a * p.potential b u y))) x / 2 * (-p.variances.2.1)) /
          gridHeat (p.variances.2.1 * (u - r)) (fun y ↦ Real.exp (a * p.potential b u y)) x) := by
      have hU : p.potential b r = fun y ↦
          a⁻¹ * Real.log (gridHeat (p.variances.2.1 * (u - r))
            (fun y ↦ Real.exp (a * p.potential b u y)) y) := hval r hr
      unfold backwardRate
      simp only [GRID0.Trial.magnetization]
      rw [hU, log_heat_identity (hG _ (hρ r hr)).1 (hGpos _ (hρ r hr)) ha_ne x,
        (hG _ (hρ r hr)).2 x]
      ring
    have hfinal := ((hGd r hr).log (hGpos _ (hρ r hr) x).ne').const_mul a⁻¹
    rw [← hrate] at hfinal
    refine hfinal.congr (fun v hv ↦ ?_) ?_
    · rw [hval v hv]
    · rw [hval r hr]
  ·
    have ha_zero : cumulative p.law l = 0 := le_antisymm (not_lt.1 ha) ha0
    have hval : ∀ v ∈ Icc l u, p.potential b v =
        fun y ↦ gridHeat (p.variances.2.1 * (u - v)) (p.potential b u) y := by
      intro v hv
      rw [hpot' v hv]
      funext y
      simp only [heatTilt, ha, ↓reduceIte]
    have hGd : ∀ v ∈ Icc l u, HasDerivWithinAt
        (fun w ↦ gridHeat (p.variances.2.1 * (u - w)) (p.potential b u) x)
        (gridHeat (p.variances.2.1 * (u - v)) (fieldLaplacian (p.potential b u)) x / 2 *
          (-p.variances.2.1)) (Icc l u) v := by
      intro v hv
      have h1 := (hHGD V _ hF x _ (hρ v hv)).2.2
      exact h1.comp v (hgd v).hasDerivWithinAt (fun w hw ↦ hρ w hw)
    have hrate : backwardRate p b (cumulative p.law l) r x =
        gridHeat (p.variances.2.1 * (u - r)) (fieldLaplacian (p.potential b u)) x / 2 *
          (-p.variances.2.1) := by
      have hU : p.potential b r = fun y ↦ gridHeat (p.variances.2.1 * (u - r)) (p.potential b u) y :=
        hval r hr
      unfold backwardRate
      rw [ha_zero, hU, (hHSL hGEM V _ hF _ (hρ r hr)).2 x]
      simp only [zero_mul, add_zero]
      ring
    have hfinal := (hGd r hr)
    rw [← hrate] at hfinal
    refine hfinal.congr (fun v hv ↦ ?_) ?_
    · rw [hval v hv]
    · rw [hval r hr]

end

end SpinGlass.W.GK053
