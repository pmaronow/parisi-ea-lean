-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK056

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical

noncomputable section

open SpinGlass SpinGlass.BP SpinGlass.BP.GK

instance gaussianVector_isProbability (V : Type) [Fintype V] :
    IsProbabilityMeasure (standardGaussianVector V) := by
  unfold standardGaussianVector standardNormal
  infer_instance

lemma gridHeat_zero_var {V : Type} [Fintype V] (F : (V → ℝ) → ℝ) (x : V → ℝ) :
    gridHeat 0 F x = F x := by
  unfold gridHeat
  simp

lemma gridHeat_const_one {V : Type} [Fintype V] (ρ : ℝ) (x : V → ℝ) :
    gridHeat ρ (fun _ ↦ (1 : ℝ)) x = 1 := by
  unfold gridHeat
  simp

lemma gridHeat_div_const {V : Type} [Fintype V] (ρ : ℝ) (F : (V → ℝ) → ℝ) (E : ℝ) (x : V → ℝ) :
    gridHeat ρ (fun y ↦ F y / E) x = gridHeat ρ F x / E := by
  unfold gridHeat
  rw [integral_div]

lemma cumulative_nonneg_real (η : OrderParameter) (q : ℝ) : 0 ≤ cumulative η q := by
  unfold cumulative
  exact ENNReal.toReal_nonneg

lemma finiteGridValue_two {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (q v : ℝ) (T : List ℝ) (x : V → ℝ) :
    finiteGridValue bonds c ν (q :: v :: T) x =
      if 0 < cumulative ν q then
        (cumulative ν q)⁻¹ * Real.log (gridHeat (c * (v - q))
          (fun y ↦ Real.exp (cumulative ν q * finiteGridValue bonds c ν (v :: T) y)) x)
      else gridHeat (c * (v - q)) (finiteGridValue bonds c ν (v :: T)) x := by
  rfl

lemma transition_ratio {V : Type} [Fintype V] (p : GRID0.Trial V) (b : Bond V → ℝ)
    (q v : ℝ) (x : V → ℝ) (h : (V → ℝ) → ℝ) (a : ℝ)
    (hseg : q = v ∨ p.segment q v = [q, v]) (ha : cumulative p.law q = a)
    (hpos : 0 < a → 0 < gridHeat (p.variances.2.1 * (v - q))
      (fun y ↦ Real.exp (a * p.potential b v y)) x) :
    p.transition b q v x h =
      gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y) * h y) x /
        gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x := by
  have hnn : 0 ≤ a := ha ▸ cumulative_nonneg_real p.law q
  rcases hseg with hqv | hseg
  · subst hqv
    unfold GRID0.Trial.transition
    simp only [GRID0.Trial.segment, ↓reduceIte]
    simp only [gridHistoryMean]
    rw [sub_self, mul_zero, gridHeat_zero_var, gridHeat_zero_var,
      mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  · unfold GRID0.Trial.transition
    rw [hseg]
    simp only [gridHistoryMean, tiltedGridStep, List.nil_append]
    rw [finiteGridValue_two, ha]
    have hpot : ∀ y, finiteGridValue b p.variances.2.1 p.law (v :: p.tailAt v) y =
        p.potential b v y := fun _ => rfl
    simp only [hpot]
    by_cases hpa : 0 < a
    · have hE := hpos hpa
      simp only [hpa, ↓reduceIte]
      rw [← gridHeat_div_const]
      congr 1
      funext y
      have hane : a ≠ 0 := hpa.ne'
      have e1 : a * (p.potential b v y - a⁻¹ * Real.log
          (gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x)) =
          a * p.potential b v y - Real.log
          (gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hane, one_mul]
      rw [e1, Real.exp_sub, Real.exp_log hE]
      ring
    · have ha0 : a = 0 := le_antisymm (not_lt.1 hpa) hnn
      subst ha0
      simp [gridHeat_const_one]

lemma IET_restrict {V : Type} [Fintype V] {l u l' u' : ℝ} {F Dt : ℝ → (V → ℝ) → ℝ}
    (h : IsExponentialTransitionTest l u F Dt) (hl : l ≤ l') (hu : u' ≤ u) :
    IsExponentialTransitionTest l' u' F Dt := by
  obtain ⟨h1, h2, C, hC, h3⟩ := h
  have hsub : Icc l' u' ⊆ Icc l u := Icc_subset_Icc hl hu
  exact ⟨fun r hr => ⟨(h1 r (hsub hr)).1, fun y => ((h1 r (hsub hr)).2 y).mono hsub⟩,
    h2.mono (Set.prod_mono hsub Subset.rfl), C, hC, fun r hr => h3 r (hsub hr)⟩

lemma IET_slice {V : Type} [Fintype V] {l u : ℝ} {F Dt : ℝ → (V → ℝ) → ℝ}
    (h : IsExponentialTransitionTest l u F Dt) {v : ℝ} (hv : v ∈ Icc l u) :
    Continuous (fun y ↦ F v y) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |F v y| ≤ C * Real.exp (C * ‖y‖) := by
  obtain ⟨-, hcont, C, hC, hb⟩ := h
  have h1 : ContinuousOn (fun y : V → ℝ ↦ (fun z : ℝ × (V → ℝ) ↦ (F z.1 z.2,
      Dt z.1 z.2, GRID0.coordinatePartial (F z.1) z.2, GRID0.fieldHessian (F z.1) z.2)) (v, y))
      univ :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hv, mem_univ _⟩)
  refine ⟨continuousOn_univ.1 (continuous_fst.comp_continuousOn h1), C, hC,
    fun y => (hb v hv y).1⟩

lemma gridHeat_pos_of_exp {V : Type} [Fintype V] (hGEM : GaussianExponentialMoment) {ρ : ℝ}
    (x : V → ℝ) {g : (V → ℝ) → ℝ} (hc : Continuous g) (hg : ∀ y, 0 < g y)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C * Real.exp (C * ‖y‖)) :
    0 < gridHeat ρ g x := by
  have hint : Integrable (fun z : V → ℝ ↦ g (fun i ↦ x i + Real.sqrt ρ * z i))
      (standardGaussianVector V) := by
    refine Integrable.mono'
      ((hGEM V (C * Real.sqrt ρ)).const_mul (C * Real.exp (C * ‖x‖)))
      (hc.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hnorm : ‖(fun i ↦ x i + Real.sqrt ρ * z i)‖ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      have h2 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
      calc |x i + Real.sqrt ρ * z i| ≤ |x i| + |Real.sqrt ρ * z i| := abs_add_le _ _
        _ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ρ)]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg ρ))
    have hexp : Real.exp (C * ‖(fun i ↦ x i + Real.sqrt ρ * z i)‖) ≤
        Real.exp (C * ‖x‖) * Real.exp (C * Real.sqrt ρ * ‖z‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hnorm hC
      linarith [show C * (‖x‖ + Real.sqrt ρ * ‖z‖) = C * ‖x‖ + C * Real.sqrt ρ * ‖z‖ by ring]
    rw [Real.norm_eq_abs]
    calc |g (fun i ↦ x i + Real.sqrt ρ * z i)|
        ≤ C * Real.exp (C * ‖(fun i ↦ x i + Real.sqrt ρ * z i)‖) := hb _
      _ ≤ C * (Real.exp (C * ‖x‖) * Real.exp (C * Real.sqrt ρ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hexp hC
      _ = C * Real.exp (C * ‖x‖) * Real.exp (C * Real.sqrt ρ * ‖z‖) := by ring
  unfold gridHeat
  refine (integral_pos_iff_support_of_nonneg (fun z => (hg _).le) hint).2 ?_
  have hsupp : Function.support (fun z : V → ℝ ↦ g (fun i ↦ x i + Real.sqrt ρ * z i)) = univ :=
    Set.eq_univ_of_forall fun z => (hg _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

lemma gridHeat_zero_of_pointwise {V : Type} [Fintype V] {ρ : ℝ} {G : (V → ℝ) → ℝ}
    (x : V → ℝ) (h : ∀ y, G y = 0) : gridHeat ρ G x = 0 := by
  have : G = fun _ ↦ 0 := funext h
  subst this
  simp [gridHeat]

lemma gridHeat_congr_pointwise {V : Type} [Fintype V] {ρ : ℝ} {G G' : (V → ℝ) → ℝ}
    (x : V → ℝ) (h : ∀ y, G y = G' y) : gridHeat ρ G x = gridHeat ρ G' x := by
  have : G = G' := funext h
  rw [this]

lemma coordinatePartial_const {V : Type} (y : V → ℝ) (i : V) :
    GRID0.coordinatePartial (fun _ : V → ℝ ↦ (1 : ℝ)) y i = 0 := by
  simp [GRID0.coordinatePartial]

lemma coordinatePartial_zero {V : Type} (y : V → ℝ) (i : V) :
    GRID0.coordinatePartial (fun _ : V → ℝ ↦ (0 : ℝ)) y i = 0 := by
  simp [GRID0.coordinatePartial]

lemma fieldHessian_const_zero {V : Type} (y : V → ℝ) :
    GRID0.fieldHessian (fun _ : V → ℝ ↦ (1 : ℝ)) y = 0 := by
  funext i j
  simp [GRID0.fieldHessian, coordinatePartial_const, coordinatePartial_zero]

lemma generator_const {V : Type} [Fintype V] (p : GRID0.Trial V) (b : Bond V → ℝ)
    (a r : ℝ) (y : V → ℝ) :
    p.generator b a (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) r y = 0 := by
  simp [GRID0.Trial.generator, GRID0.fieldLaplacian, fieldHessian_const_zero,
    coordinatePartial_const]

lemma isTransitionTest_const {V : Type} [Fintype V] (l u : ℝ) :
    GRID0.IsTransitionTest l u (fun (_ : ℝ) (_ : V → ℝ) ↦ (1 : ℝ))
      (fun (_ : ℝ) (_ : V → ℝ) ↦ (0 : ℝ)) := by
  refine ⟨fun r _ => ⟨contDiff_const, fun x => hasDerivWithinAt_const _ _ _⟩, ?_, 1,
    fun r _ x => ?_⟩
  · refine (continuousOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : V → ℝ), (0 : Matrix V V ℝ)))).congr
      (fun z _ => ?_)
    simp only [Prod.mk.injEq, true_and]
    exact ⟨funext fun i => coordinatePartial_const z.2 i, fieldHessian_const_zero z.2⟩
  · simp [GRID0.coordinatePartial, GRID0.fieldHessian]

theorem main : SpinGlass.BP.GK.CellTransitionDerivative := by
  unfold SpinGlass.BP.GK.CellTransitionDerivative SpinGlass.BP.GK.ForwardHeatOnCell
  intro hCDF hGEM hMHD hGPR hHeat V hV p hp _hPot l u hcell hReg hBack q hq r hr f dt hT b x
  have hfeas : 0 ≤ p.variances.2.1 := hp.2.1.2.1
  have hgrid : IsTrialGrid p.law p.levels := hp.2.2
  have hgap : ∀ t ∈ p.levels, t ∉ Ioo l u := hcell.2.2.2
  have hqu : q < u := hq.2
  set a := cumulative p.law l with ha_def
  have hcum : ∀ s ∈ Ico l u, cumulative p.law s = a := fun s hs =>
    hCDF p.law p.levels hgrid l s hs.1
      (fun t ht ht' => hgap t ht ⟨ht'.1, lt_of_le_of_lt ht'.2 hs.2⟩)
  have hcq : cumulative p.law q = a := hcum q hq
  have hseg : ∀ v ∈ Icc q u, q = v ∨ p.segment q v = [q, v] := by
    intro v hv
    by_cases hqv : q = v
    · exact Or.inl hqv
    · right
      have hfilt : p.levels.filter (fun t ↦ q < t ∧ t < v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht h
        simp only [decide_eq_true_eq] at h
        exact hgap t ht ⟨lt_of_le_of_lt hq.1 h.1, lt_of_lt_of_le h.2 hv.2⟩
      unfold GRID0.Trial.segment
      simp only [hqv, ↓reduceIte, hfilt]
      rfl

  obtain ⟨hIET1, hId1⟩ := hGPR V p hp l u hcell hReg hBack (fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ (0 : ℝ)) (isTransitionTest_const l u) b
  obtain ⟨hIETf, hIdf⟩ := hGPR V p hp l u hcell hReg hBack f dt hT b
  have hIET1q := IET_restrict hIET1 hq.1 le_rfl
  have hIETq := IET_restrict hIETf hq.1 le_rfl
  have hposv : ∀ v ∈ Icc q u, 0 < a →
      0 < gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x := by
    intro v hv hpa
    have hvl : v ∈ Icc l u := ⟨hq.1.trans hv.1, hv.2⟩
    obtain ⟨hcont, C, hC, hb⟩ := IET_slice hIET1 hvl
    have hpos := gridHeat_pos_of_exp hGEM (ρ := p.variances.2.1 * (v - q))
      x (g := fun y ↦ Real.exp (a * p.potential b v y) * 1)
      (by simpa using hcont) (fun y => mul_pos (Real.exp_pos _) one_pos) hC hb
    simpa only [mul_one] using hpos
  have hEne : ∀ v ∈ Icc q u,
      gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x ≠ 0 := by
    intro v hv
    by_cases hpa : 0 < a
    · exact (hposv v hv hpa).ne'
    · have ha0 : a = 0 := le_antisymm (not_lt.1 hpa) (ha_def ▸ cumulative_nonneg_real _ _)
      rw [ha0]
      simp [gridHeat_const_one]
  have hTR : ∀ v ∈ Icc q u, ∀ h : (V → ℝ) → ℝ, p.transition b q v x h =
      gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y) * h y) x /
        gridHeat (p.variances.2.1 * (v - q)) (fun y ↦ Real.exp (a * p.potential b v y)) x :=
    fun v hv h => transition_ratio p b q v x h a (hseg v hv) hcq (fun hpa => hposv v hv hpa)

  have hE' : ∀ v ∈ Icc q u, HasDerivWithinAt
      (fun t ↦ gridHeat (p.variances.2.1 * (t - q)) (fun y ↦ Real.exp (a * p.potential b t y)) x)
      0 (Icc q u) v := by
    intro v hv
    have hvI : v ∈ Icc l u := ⟨hq.1.trans hv.1, hv.2⟩
    have h1 := hMHD hGEM hHeat V q u p.variances.2.1 hqu hfeas _ _ hIET1q v hv x
    have hfun : (fun t ↦ gridHeat (p.variances.2.1 * (t - q))
        (fun y ↦ Real.exp (a * p.potential b t y)) x) =
        (fun t ↦ gridHeat (p.variances.2.1 * (t - q))
          (fun y ↦ Real.exp (a * p.potential b t y) * (fun _ _ ↦ (1 : ℝ)) t y) x) := by
      funext t
      simp only [mul_one]
    rw [hfun]
    exact h1.congr_deriv (gridHeat_zero_of_pointwise x fun y =>
      (hId1 v hvI y).trans (by rw [generator_const]; ring))
  have hN := hMHD hGEM hHeat V q u p.variances.2.1 hqu hfeas _ _ hIETq
  have hdiv := (hN r hr x).div (hE' r hr) (hEne r hr)
  have hD := HasDerivWithinAt.congr hdiv (fun v hv => hTR v hv (f v)) (hTR r hr (f r))
  rw [hTR r hr (p.generator b a f dt r)]
  refine hD.congr_deriv ?_
  have key := gridHeat_congr_pointwise (ρ := p.variances.2.1 * (r - q)) x
    (fun y => hIdf r ⟨hq.1.trans hr.1, hr.2⟩ y)
  rw [mul_zero, sub_zero, pow_two]
  rw [key]
  exact mul_div_mul_right _ _ (hEne r hr)

end

end SpinGlass.W.GK056
