-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.Close.GC
public import Parisi.Vendor.Scalar.SpinGlassOrder.Close.GK
public import Parisi.Vendor.Scalar.SpinGlassOrder.Close.GS
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GVD030.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GVD031.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK026.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK035.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GVD003.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT001.Main
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobHeat
public import Parisi.Vendor.Scalar.SKMB.Paper.JTVariational

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.CHEN

open Filter MeasureTheory Set
open scoped Classical Topology
open GRID0 (Trial)

noncomputable section

private local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem mix_eq_parisiMix (μ ν : OrderParameter) (θ : ℝ) :
    GRID0.mix μ ν θ = Paper.parisiMix μ ν θ := by
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · simp [GRID0.mix, Paper.parisiMix, hθ]
    rfl
  · simp [GRID0.mix, Paper.parisiMix, hθ]

private theorem cumulative_dirac (q : Icc (0 : ℝ) 1) (s : ℝ) :
    cumulative (orderDirac q) s = if (q : ℝ) ≤ s then 1 else 0 := by
  have h := W.WIT001.main q q
  simpa only [h.1, sub_zero, one_mul, zero_mul, add_zero] using
    (h.2 0 ⟨le_rfl, zero_le_one⟩).1 s

private theorem dirac_on_grid (q : Icc (0 : ℝ) 1) (levels : List ℝ)
    (hGrid : GRID0.IsGrid levels) (hq : (q : ℝ) ∈ levels) :
    IsTrialGrid (orderDirac q) levels := by
  have h := W.WIT001.main q q
  simpa only [h.1] using (h.2 0 ⟨le_rfl, zero_le_one⟩).2.2 levels hGrid hq hq

private theorem dirac_valid {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ)
    (q : Icc (0 : ℝ) 1) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (diracGridTrial t γ q).Valid := by
  have hGrid : GRID0.IsGrid [0, (q : ℝ), 1] := by
    simp [GRID0.IsGrid, hq.1, hq.2, zero_lt_one]
  exact ⟨by simp, ⟨fun _ ↦ le_rfl, ht.le, hγ⟩, dirac_on_grid q [0, (q : ℝ), 1] hGrid (by simp)⟩

private theorem unit_slope (p : Trial Unit) (s : ℝ) :
    p.overlapSlope s = p.variances.2.1 * p.expectAt s (fun b x ↦ p.hessian b s x () () ^ 2) := by
  simp [Trial.overlapSlope, Matrix.trace, Matrix.mul_apply, pow_two]

private theorem unit_overlap (p : Trial Unit) (hp : p.Valid) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    p.meanOverlap s = p.expectAt s (fun b x ↦ p.magnetization b s x () ^ 2) := by
  have h := ((Close.GC.closed Close.GK.closed Unit p hp).2.1 s hs).1
  simpa using h

private theorem measurable_sech : Measurable Paper.sech := by
  unfold Paper.sech
  exact measurable_const.div Real.continuous_cosh.measurable

private theorem measurable_scalar_heat (f : ℝ → ℝ) (hf : Measurable f) (d : ℝ) :
    Measurable (scalarGaussianHeat f d) := by
  have h : Measurable (fun xz : ℝ × ℝ ↦ f (xz.1 + Real.sqrt d * xz.2)) :=
    hf.comp (measurable_fst.add (measurable_const.mul measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardNormal)).measurable

private theorem abs_heat_sech_sq_le_one (d x : ℝ) :
    |scalarGaussianHeat (fun y ↦ Paper.sech y ^ 2) d x| ≤ 1 := by
  simpa [scalarGaussianHeat, Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := standardNormal) (C := 1)
      (f := fun z ↦ Paper.sech (x + Real.sqrt d * z) ^ 2)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Paper.sech_sq_le_one _))

private theorem right_field_average (hPotential : DiracCellPotentials)
    (hLeft : DiracLeftFieldAverage) (hTransition : DiracRightTransition)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (q : Icc (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (q : ℝ) 1)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    (diracGridTrial t γ q).expectAt s (fun _ x ↦ f (x ())) =
      WIT.averagedDoob (γ + t * (q : ℝ)) (t * (s - (q : ℝ))) f := by
  let p := diracGridTrial t γ q
  let d := (t * (s - (q : ℝ))).toNNReal
  have hTest : Measurable (fun bx : (Bond Unit → ℝ) × (Unit → ℝ) ↦ f (bx.2 ())) :=
    hf.comp ((measurable_pi_apply ()).comp measurable_snd)
  have hHist := W.GVD003.main Close.GK.closed Unit p (dirac_valid ht hγ q hq) q q.property
  have hTower := ((hHist.2 _ hTest ⟨C, fun bx ↦ hC (bx.2 ())⟩).2.2 s hs).2
  have hTransition' :
      (fun b x ↦ p.transition b q s x (fun y ↦ f (y ()))) =
        fun _ x ↦ Paper.doobOperator d f (x ()) :=
    funext fun b ↦ funext fun x ↦ hTransition hPotential t γ ht q hq s hs b x f hf ⟨C, hC⟩
  rw [hTransition'] at hTower
  rw [← hTower]
  exact hLeft t γ ht hγ q hq q ⟨q.property.1, le_rfl⟩
    _ (Paper.measurable_doobOperator d f hf)
    ⟨C, fun x ↦ by
      simpa only [Real.norm_eq_abs] using
        Paper.norm_doobOperator_le d f hf C (fun y ↦ by simpa only [Real.norm_eq_abs] using hC y) x⟩

private theorem gap_antitone {M D : ℝ → ℝ} {a b : ℝ}
    (hDeriv : ∀ x ∈ Icc a b, HasDerivWithinAt M (D x) (Icc a b) x)
    (hBound : ∀ x ∈ Icc a b, D x ≤ 1) :
    AntitoneOn (fun x ↦ M x - x) (Icc a b) := by
  have h x hx := (hDeriv x hx).sub (hasDerivWithinAt_id x (Icc a b))
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ D x - 1) (convex_Icc a b)
    (fun x hx ↦ (h x hx).continuousWithinAt)
    (fun x hx ↦ (h x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ sub_nonpos.mpr (hBound x (interior_subset hx)))

private theorem dirac_overlap_signs (hPotential : DiracCellPotentials)
    (hSpatial : DiracSpatialDerivatives) (hLeft : DiracLeftFieldAverage)
    (hTransition : DiracRightTransition) (hJensen : GaussianHeatSquareBound)
    (hDoob : CenteredDoobFourthMomentBound) (hCosh : CoshTiltFourthMomentBound)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (q : Icc (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hFix : (q : ℝ) = WIT.tanhSquareAverage (γ + t * (q : ℝ)))
    (hAT : t * pointMassStabilityIntegral t γ q ≤ 1) :
    let p := diracGridTrial t γ q
    (∀ s ∈ Icc (0 : ℝ) (q : ℝ), s ≤ p.meanOverlap s) ∧
    (∀ s ∈ Icc (q : ℝ) 1, p.meanOverlap s ≤ s) := by
  let p := diracGridTrial t γ q
  have hp : p.Valid := dirac_valid ht hγ q hq
  obtain ⟨hMag, hHessL, hHessR⟩ := hSpatial hPotential t γ ht q hq
  have hInterface : p.meanOverlap q = (q : ℝ) := by
    have hTanh : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun x ↦ (Paper.hasDerivAt_tanh x).continuousAt
    rw [unit_overlap p hp q q.property]
    simp only [p, hMag]
    exact (hLeft t γ ht hγ q hq q ⟨q.property.1, le_rfl⟩
      (fun x ↦ Real.tanh x ^ 2) (hTanh.pow 2).measurable
      ⟨1, fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg (Real.tanh x)), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le⟩).trans hFix.symm
  have hStability :
      scalarGaussianHeat (fun x ↦ Paper.sech x ^ 4) (γ + t * (q : ℝ)) 0 =
        pointMassStabilityIntegral t γ q := by
    simp only [scalarGaussianHeat, Paper.sech, zero_add, one_div, pointMassStabilityIntegral]
  have hSlopeL : ∀ s ∈ Icc (0 : ℝ) (q : ℝ), p.overlapSlope s ≤ 1 := by
    intro s hs
    let d := t * ((q : ℝ) - s)
    have hv : 0 ≤ γ + t * s := add_nonneg hγ (mul_nonneg ht.le hs.1)
    have hd : 0 ≤ d := mul_nonneg ht.le (sub_nonneg.mpr hs.2)
    rw [unit_slope p s]
    change t * (diracGridTrial t γ q).expectAt s (fun b x ↦
      (diracGridTrial t γ q).hessian b s x () () ^ 2) ≤ 1
    simp only [hHessL s hs]
    rw [hLeft t γ ht hγ q hq s hs _ ((measurable_scalar_heat _ (measurable_sech.pow_const 2) d).pow_const 2)
      ⟨1, fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_heat_sech_sq_le_one d x)⟩]
    have h := hJensen (γ + t * s) d hv hd
    rw [show γ + t * s + d = γ + t * (q : ℝ) by dsimp [d]; ring, hStability] at h
    exact (mul_le_mul_of_nonneg_left h ht.le).trans hAT
  have hSlopeR : ∀ s ∈ Icc (q : ℝ) 1, p.overlapSlope s ≤ 1 := by
    intro s hs
    have hv : 0 ≤ γ + t * (q : ℝ) := add_nonneg hγ (mul_nonneg ht.le q.property.1)
    have hd : 0 ≤ t * (s - (q : ℝ)) := mul_nonneg ht.le (sub_nonneg.mpr hs.1)
    rw [unit_slope p s]
    change t * (diracGridTrial t γ q).expectAt s (fun b x ↦
      (diracGridTrial t γ q).hessian b s x () () ^ 2) ≤ 1
    simp only [hHessR s hs, ← pow_mul]
    rw [right_field_average hPotential hLeft hTransition ht hγ q hq s hs _
      (measurable_sech.pow_const 4) 1 (fun x ↦ by
        rw [abs_of_nonneg (pow_nonneg (Paper.sech_pos x).le _)]
        exact Paper.sech_fourth_le_one x)]
    have h := hDoob hCosh (γ + t * (q : ℝ)) (t * (s - (q : ℝ))) hv hd
    rw [hStability] at h
    exact (mul_le_mul_of_nonneg_left h ht.le).trans hAT
  have hCellL : p.IsCell 0 q := by
    refine ⟨le_rfl, hq.1, hq.2.le, ?_⟩
    intro r hr
    simp only [p, diracGridTrial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [not_lt.mpr hq.2.le]
  have hCellR : p.IsCell q 1 := by
    refine ⟨hq.1.le, hq.2, le_rfl, ?_⟩
    intro r hr
    simp only [p, diracGridTrial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [not_lt.mpr hq.1.le]
  obtain ⟨-, -, -, -, -, -, hDeriv, -⟩ := Close.GC.closed Close.GK.closed Unit p hp
  have hAntiL := gap_antitone (fun s hs ↦ (hDeriv 0 q hCellL s hs).1) hSlopeL
  have hAntiR := gap_antitone (fun s hs ↦ (hDeriv q 1 hCellR s hs).1) hSlopeR
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h := hAntiL hs ⟨hq.1.le, le_rfl⟩ hs.2
    simpa only [hInterface, sub_self, sub_nonneg] using h
  · have h := hAntiR ⟨le_rfl, hq.2.le⟩ hs hs.1
    simpa only [hInterface, sub_self, sub_nonpos] using h

private theorem meanOverlap_refine (p : Trial Unit) (hp : p.Valid) (levels : List ℝ)
    (hGrid : IsTrialGrid p.law levels) (hSub : ∀ s ∈ p.levels, s ∈ levels)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ({ p with levels := levels } : Trial Unit).meanOverlap s = p.meanOverlap s := by
  let p' : Trial Unit := { p with levels := levels }
  have hp' : p'.Valid := ⟨hp.1, hp.2.1, hGrid⟩
  obtain ⟨hTr, -, -, hRef, -, -, -, hMagBound, hJet, -⟩ := Close.GK.closed.2.2 Unit p hp
  have hCompare := hRef levels hGrid hSub
  have hMag (b : Bond Unit → ℝ) (x : Unit → ℝ) :
      p'.magnetization b s x = p.magnetization b s x := by
    unfold Trial.magnetization
    rw [show p'.potential b s = p.potential b s from funext (hCompare.2.1 s hs b)]
  let T := (Bond Unit → ℝ) × (Unit → ℝ)
  have hAt : Continuous (fun bx : T ↦
      (p.potential bx.1 s bx.2, p.magnetization bx.1 s bx.2, p.hessian bx.1 s bx.2)) := by
    have hMap : MapsTo (fun bx : T ↦ (s, bx)) univ (Icc (0 : ℝ) 1 ×ˢ (univ : Set T)) :=
      fun _ _ ↦ ⟨hs, mem_univ _⟩
    simpa only [continuousOn_univ, Function.comp_def, id_eq] using
      hJet.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  have hTest : Measurable (fun bx : T ↦ p.magnetization bx.1 s bx.2 () ^ 2) :=
    (((continuous_apply ()).comp hAt.snd.fst).pow 2).measurable
  have hBound : ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ), |p.magnetization b s x () ^ 2| ≤ 1 := by
    intro b x
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hMagBound s hs b x ())
  change p'.meanOverlap s = p.meanOverlap s
  rw [unit_overlap p' hp' s hs, unit_overlap p hp s hs]
  simp only [hMag]
  rw [W.GVD003.expectAt_eq_transition p' hp' s hs, W.GVD003.expectAt_eq_transition p hp s hs]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  let b : Bond Unit → ℝ := fun e ↦ ω (.inl e)
  let x := fieldValue ω
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hTr' := (Close.GK.closed.2.2 Unit p' hp').1
  have hMeas : Measurable (fun y ↦ p.magnetization b s y () ^ 2) :=
    hTest.comp (measurable_const.prodMk measurable_id : Measurable (fun y ↦ (b, y)))
  change p'.transition b 0 s x (fun y ↦ p.magnetization b s y () ^ 2) =
    p.transition b 0 s x (fun y ↦ p.magnetization b s y () ^ 2)
  rw [((hTr' 0 h0 s hs).2 b x).2 _ hMeas ⟨1, hBound b⟩ |>.2,
    ((hTr 0 h0 s hs).2 b x).2 _ hMeas ⟨1, hBound b⟩ |>.2, hCompare.2.2.1 0 h0 s hs b x]

private theorem right_deriv_from_Icc {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivWithinAt f d (Icc (0 : ℝ) 1) 0) :
    HasDerivWithinAt f d (Ioi (0 : ℝ)) 0 := by
  apply (h.mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1))).congr_set
  filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact propext ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hx.le⟩⟩

private theorem compare_on_grid (hConvex : ParisiMixtureConvex)
    {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (q : Icc (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) (Φ : OrderParameter → ℝ) (hΦ : IsParisiFunctional t γ Φ)
    (hLeft : ∀ s ∈ Icc (0 : ℝ) (q : ℝ), s ≤ (diracGridTrial t γ q).meanOverlap s)
    (hRight : ∀ s ∈ Icc (q : ℝ) 1, (diracGridTrial t γ q).meanOverlap s ≤ s)
    (η : OrderParameter) (levels : List ℝ) (hη : IsTrialGrid η levels) :
    Φ (orderDirac q) ≤ Φ η := by
  let p := diracGridTrial t γ q
  have hp : p.Valid := dirac_valid ht hγ q hq
  let p' := p.refine levels
  have hp' : p'.Valid := (Close.GK.closed.2.2 Unit p hp).2.2.1 levels
    (fun _ hs ↦ W.GK026.mem_Icc_of_head_getLast hη.2.2.1 hη.1 hη.2.1 hs)
  have hSub : ∀ s ∈ p.levels, s ∈ p'.levels := by
    intro s hs
    simpa only [p', Trial.refine, Finset.mem_sort, Finset.mem_union, List.mem_toFinset] using
      (Or.inl hs : s ∈ p.levels ∨ s ∈ levels)
  have hη' : IsTrialGrid η p'.levels := by
    refine ⟨hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1, ?_⟩
    filter_upwards [hη.2.2.2] with x hx
    simpa only [p', Trial.refine, Finset.mem_sort, Finset.mem_union, List.mem_toFinset] using
      (Or.inr hx : (x : ℝ) ∈ p.levels ∨ (x : ℝ) ∈ levels)
  obtain ⟨-, hDeriv, -⟩ :=
    (Close.GS.closed Close.GK.closed Close.GC.closed).2.2.1 Unit p' hp' η hη'
  let d := (t / 2) * (∫ s in (0 : ℝ)..1,
    (cumulative η s - cumulative (orderDirac q) s) * (p'.meanOverlap s - s))
  have hd : 0 ≤ d := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one (fun s hs ↦ ?_))
    rw [show p'.meanOverlap s = p.meanOverlap s from
      meanOverlap_refine p hp p'.levels hp'.2.2 hSub s hs, cumulative_dirac]
    by_cases hqs : (q : ℝ) ≤ s
    · rw [ite_eq_left hqs]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Paper.parisiCDF_le_one η s))
        (sub_nonpos.mpr (hRight s ⟨hqs, hs.2⟩))
    · rw [ite_eq_right hqs, sub_zero]
      exact mul_nonneg (Paper.parisiCDF_nonneg η s)
        (sub_nonneg.mpr (hLeft s ⟨hs.1, (lt_of_not_ge hqs).le⟩))
  have hΦDeriv : HasDerivWithinAt (fun θ ↦ Φ (GRID0.mix (orderDirac q) η θ)) d (Icc 0 1) 0 := by
    apply (show HasDerivWithinAt (fun θ ↦
      ({ p' with law := GRID0.mix p'.law η θ } : Trial Unit).energy) d (Icc 0 1) 0 from hDeriv).congr_of_mem
    · intro θ hθ
      have hMix := W.GK035.main p'.law η p'.levels hp'.2.2 hη' θ hθ
      have hScalar := W.GVD031.main W.GVD030.main Unit (by simp)
        t γ ht.le hγ (GRID0.mix p'.law η θ) p'.levels
      exact (hΦ.2 _ _ hMix).trans hScalar.symm
    · exact ⟨le_rfl, zero_le_one⟩
  have hMin := (Paper.convex_minimum_iff_right_deriv_nonneg
    (hConvex t γ ht hγ Φ hΦ (orderDirac q) η) (right_deriv_from_Icc hΦDeriv)).mpr hd
  simpa only [mix_eq_parisiMix, Paper.parisiMix_zero, Paper.parisiMix_one] using
    hMin 1 ⟨zero_le_one, le_rfl⟩

theorem sufficiency (hConvex : ParisiMixtureConvex) (hPotential : DiracCellPotentials)
    (hSpatial : DiracSpatialDerivatives) (hLeft : DiracLeftFieldAverage)
    (hTransition : DiracRightTransition) (hJensen : GaussianHeatSquareBound)
    (hCosh : CoshTiltFourthMomentBound) (hDoob : CenteredDoobFourthMomentBound) : Sufficiency := by
  intro t γ ht hγ q hq hFix hAT Φ μ hPair
  let q' : Icc (0 : ℝ) 1 := ⟨q, Ioo_subset_Icc_self hq⟩
  have hΦ := (hPair.1 Φ).mpr rfl
  obtain ⟨hBelow, hAbove⟩ :=
    dirac_overlap_signs hPotential hSpatial hLeft hTransition hJensen hDoob hCosh ht hγ.le q' hq hFix hAT
  have hMin : IsParisiMinimizer Φ (orderDirac q') := by
    intro η
    refine ge_of_tendsto ((hΦ.1.continuousAt (x := η)).tendsto.comp (scalarTrialApproximation_tendsto η)) ?_
    exact Eventually.of_forall fun n ↦ compare_on_grid hConvex ht hγ.le q' hq Φ hΦ hBelow hAbove
      (scalarTrialApproximation η n) (scalarTrialNodes n) (scalarTrialApproximation_isTrialGrid η n)
  exact ((hPair.2 _).mp hMin).symm

theorem assembly (hConvex : ParisiMixtureConvex) (hPotential : DiracCellPotentials)
    (hSpatial : DiracSpatialDerivatives) (hLeft : DiracLeftFieldAverage)
    (hTransition : DiracRightTransition) (hJensen : GaussianHeatSquareBound)
    (hCosh : CoshTiltFourthMomentBound) (hDoob : CenteredDoobFourthMomentBound)
    (hRS : REMP.ReplicaSymmetricFixedPoint) (hInstability : REMP.PositiveFieldInstability) :
    Target := by
  have hSuff := sufficiency hConvex hPotential hSpatial hLeft hTransition hJensen hCosh hDoob
  refine ⟨hSuff, hRS, ?_⟩
  intro t γ ht hγ q hq hFix Φ μ hPair
  have hStrict := fun h ↦ hInstability t γ ht hγ q hq hFix h Φ μ hPair
  have hWeak := fun h ↦ hSuff t γ ht hγ q hq hFix h Φ μ hPair
  have hDirac : (∃ r : Icc (0 : ℝ) 1, μ = orderDirac r) ↔
      t * pointMassStabilityIntegral t γ q ≤ 1 := by
    refine ⟨fun h ↦ le_of_not_gt (fun hAT ↦ ?_), fun h ↦ ⟨_, hWeak h⟩⟩
    exact (ne_of_gt (hStrict hAT)) ((overlapVariance_eq_zero_iff μ).mpr h)
  refine ⟨hDirac, ⟨fun h ↦ lt_of_not_ge (fun hAT ↦ ?_), hStrict⟩⟩
  exact (ne_of_gt h) ((overlapVariance_eq_zero_iff μ).mpr (hDirac.mpr hAT))

end
end SpinGlass.BP.CHEN
