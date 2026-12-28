-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK054

open MeasureTheory Filter Topology Set
open SpinGlass SpinGlass.BP SpinGlass.BP.GK

noncomputable section

theorem norm_fieldShift_le {V : Type} [Fintype V] (ρ : ℝ) (x z : V → ℝ) :
    ‖fieldShift ρ x z‖ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
  have h : fieldShift ρ x z = x + Real.sqrt ρ • z := by
    funext i
    simp [fieldShift]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem majorant_le {V : Type} [Fintype V] {C D ρ : ℝ} (hC : 0 ≤ C) (hD : Real.sqrt ρ ≤ D)
    (x z : V → ℝ) :
    C * Real.exp (C * ‖fieldShift ρ x z‖) ≤
      C * Real.exp (C * ‖x‖) * Real.exp ((C * D) * ‖z‖) := by
  have h1 : ‖fieldShift ρ x z‖ ≤ ‖x‖ + D * ‖z‖ := by
    have h2 : Real.sqrt ρ * ‖z‖ ≤ D * ‖z‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg z)
    linarith [norm_fieldShift_le ρ x z]
  have h3 : C * ‖fieldShift ρ x z‖ ≤ C * (‖x‖ + D * ‖z‖) :=
    mul_le_mul_of_nonneg_left h1 hC
  have h4 : C * (‖x‖ + D * ‖z‖) = C * ‖x‖ + (C * D) * ‖z‖ := by ring
  have h5 : Real.exp (C * ‖fieldShift ρ x z‖) ≤ Real.exp (C * ‖x‖) * Real.exp ((C * D) * ‖z‖) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h3, h4])
  calc C * Real.exp (C * ‖fieldShift ρ x z‖)
      ≤ C * (Real.exp (C * ‖x‖) * Real.exp ((C * D) * ‖z‖)) :=
        mul_le_mul_of_nonneg_left h5 hC
    _ = C * Real.exp (C * ‖x‖) * Real.exp ((C * D) * ‖z‖) := by ring

theorem continuous_fieldShift {V : Type} [Fintype V] (ρ : ℝ) (x : V → ℝ) :
    Continuous (fun z : V → ℝ ↦ fieldShift ρ x z) := by
  unfold fieldShift
  fun_prop

theorem integrable_fieldShift {V : Type} [Fintype V] {g : (V → ℝ) → ℝ} (hg : Continuous g)
    {C D : ℝ} (hC : 0 ≤ C) (hbd : ∀ y, |g y| ≤ C * Real.exp (C * ‖y‖))
    (hG : GaussianExponentialMoment) (ρ : ℝ) (hD : Real.sqrt ρ ≤ D) (x : V → ℝ) :
    Integrable (fun z ↦ g (fieldShift ρ x z)) (standardGaussianVector V) := by
  refine Integrable.mono' ((hG V (C * D)).const_mul (C * Real.exp (C * ‖x‖)))
    (hg.comp (continuous_fieldShift ρ x)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbd _).trans (majorant_le hC hD x z)

theorem exists_mvt_point {g g' : ℝ → ℝ} {l u a b : ℝ}
    (hd : ∀ s ∈ Icc l u, HasDerivWithinAt g (g' s) (Icc l u) s)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≠ b) :
    ∃ s ∈ Icc l u, |s - a| ≤ |b - a| ∧ g b - g a = g' s * (b - a) := by
  have hcont : ContinuousOn g (Icc l u) := fun s hs ↦ (hd s hs).continuousWithinAt
  rcases lt_or_gt_of_ne hab with h | h
  · have hsub : Ioo a b ⊆ Icc l u := fun s hs ↦ ⟨le_trans ha.1 hs.1.le, le_trans hs.2.le hb.2⟩
    obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope g g' h
      (hcont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun s hs ↦ (hd s (hsub hs)).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ha.1 hs.1) (lt_of_lt_of_le hs.2 hb.2)))
    have hne : b - a ≠ 0 := (sub_pos.2 h).ne'
    refine ⟨s, hsub hs, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.2 hs.1), abs_of_pos (sub_pos.2 h)]
      linarith [hs.2]
    · rw [hs', div_mul_cancel₀ _ hne]
  · have hsub : Ioo b a ⊆ Icc l u := fun s hs ↦ ⟨le_trans hb.1 hs.1.le, le_trans hs.2.le ha.2⟩
    obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope g g' h
      (hcont.mono (Icc_subset_Icc hb.1 ha.2))
      (fun s hs ↦ (hd s (hsub hs)).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hb.1 hs.1) (lt_of_lt_of_le hs.2 ha.2)))
    have hne : a - b ≠ 0 := (sub_pos.2 h).ne'
    refine ⟨s, hsub hs, ?_, ?_⟩
    · rw [abs_sub_comm b a, abs_of_pos (sub_pos.2 h),
        abs_of_nonpos (by linarith [hs.2] : s - a ≤ 0)]
      linarith [hs.1]
    · rw [hs', div_mul_eq_mul_div, eq_div_iff hne]
      ring

theorem tendsto_observable_slope {V : Type} [Fintype V] {l u c : ℝ}
    {f dt : ℝ → (V → ℝ) → ℝ}
    (hd : ∀ s ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ f t y) (dt s y) (Icc l u) s)
    (hdt : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ dt z.1 z.2) (Icc l u ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc l u) (x z : V → ℝ) :
    Tendsto (fun t ↦ (t - r)⁻¹ *
        (f t (fieldShift (c * (t - l)) x z) - f r (fieldShift (c * (t - l)) x z)))
      (𝓝[Icc l u \ {r}] r) (𝓝 (dt r (fieldShift (c * (r - l)) x z))) := by
  have hyc : Continuous (fun t : ℝ ↦ fieldShift (c * (t - l)) x z) := by
    unfold fieldShift
    fun_prop
  have hex : ∀ t : ℝ, ∃ s : ℝ, t ∈ Icc l u \ {r} →
      (s ∈ Icc l u ∧ |s - r| ≤ |t - r| ∧
        (t - r)⁻¹ * (f t (fieldShift (c * (t - l)) x z) - f r (fieldShift (c * (t - l)) x z))
          = dt s (fieldShift (c * (t - l)) x z)) := by
    intro t
    by_cases ht : t ∈ Icc l u \ {r}
    · have htr : t ≠ r := fun h ↦ ht.2 (mem_singleton_iff.2 h)
      obtain ⟨s, hs, hsabs, heq⟩ :=
        exists_mvt_point (g := fun s ↦ f s (fieldShift (c * (t - l)) x z))
          (g' := fun s ↦ dt s (fieldShift (c * (t - l)) x z))
          (fun s hs ↦ hd s hs _) hr ht.1 htr.symm
      refine ⟨s, fun _ ↦ ⟨hs, hsabs, ?_⟩⟩
      have heq' : f t (fieldShift (c * (t - l)) x z) - f r (fieldShift (c * (t - l)) x z)
          = dt s (fieldShift (c * (t - l)) x z) * (t - r) := heq
      have hne : t - r ≠ 0 := sub_ne_zero.2 htr
      rw [heq']
      field_simp
    · exact ⟨r, fun h ↦ absurd h ht⟩
  choose σ hσ using hex
  have hσ0 : Tendsto σ (𝓝[Icc l u \ {r}] r) (𝓝 r) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[Icc l u \ {r}] r) (𝓝 r) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 : Tendsto (fun t : ℝ ↦ t - r) (𝓝[Icc l u \ {r}] r) (𝓝 0) := by
      have := hid.sub_const r
      rwa [sub_self] at this
    have hlim : Tendsto (fun t : ℝ ↦ |t - r|) (𝓝[Icc l u \ {r}] r) (𝓝 0) := by
      have := (continuous_abs.tendsto 0).comp h1
      simp only [Function.comp_def, abs_zero] at this
      exact this
    have hd0 : Tendsto (fun t ↦ dist (σ t) r) (𝓝[Icc l u \ {r}] r) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t ↦ dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨_, h2, _⟩ := hσ t ht
      rw [Real.dist_eq]
      exact h2
    exact tendsto_iff_dist_tendsto_zero.2 hd0
  have hpair : Tendsto (fun t ↦ (σ t, fieldShift (c * (t - l)) x z))
      (𝓝[Icc l u \ {r}] r) (𝓝[Icc l u ×ˢ univ] (r, fieldShift (c * (r - l)) x z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact hσ0.prodMk_nhds ((hyc.tendsto r).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(hσ t ht).1, mem_univ _⟩
  have hcw : ContinuousWithinAt (fun z' : ℝ × (V → ℝ) ↦ dt z'.1 z'.2) (Icc l u ×ˢ univ)
      (r, fieldShift (c * (r - l)) x z) :=
    hdt.continuousWithinAt ⟨hr, mem_univ _⟩
  refine Tendsto.congr' ?_ (hcw.tendsto.comp hpair)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hσ t ht).2.2.symm

theorem main : SpinGlass.BP.GK.MovingHeatDerivative := by
  unfold SpinGlass.BP.GK.MovingHeatDerivative
  intro hG hH V _ l u c hlu hc f dt hT r hr x
  unfold SpinGlass.BP.GK.IsExponentialTransitionTest at hT
  obtain ⟨hreg, hdtc, C, hC, hbd⟩ := hT
  have hd : ∀ s ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ f t y) (dt s y) (Icc l u) s :=
    fun s hs y ↦ (hreg s hs).2 y
  have hdcont : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ dt z.1 z.2) (Icc l u ×ˢ univ) :=
    continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hdtc)
  have hf_bd : ∀ s ∈ Icc l u, ∀ y, |f s y| ≤ C * Real.exp (C * ‖y‖) :=
    fun s hs y ↦ (hbd s hs y).1
  have hdt_bd : ∀ s ∈ Icc l u, ∀ y, |dt s y| ≤ C * Real.exp (C * ‖y‖) :=
    fun s hs y ↦ (hbd s hs y).2.1
  have hdt_cont : ∀ s ∈ Icc l u, Continuous (fun y : V → ℝ ↦ dt s y) := fun s hs ↦
    continuousOn_univ.1
      (hdcont.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
        fun y _ ↦ ⟨hs, mem_univ _⟩)

  have hIHT : IsHeatTest (f r) :=
    ⟨(hreg r hr).1, C, hC, fun y ↦ ⟨(hbd r hr y).1, (hbd r hr y).2.2.1, (hbd r hr y).2.2.2⟩⟩
  have hρr : 0 ≤ c * (r - l) := mul_nonneg hc (sub_nonneg.2 hr.1)
  obtain ⟨-, hint_Δ, hderiv⟩ := hH V (f r) hIHT x (c * (r - l)) hρr
  have hD : ∀ s ∈ Icc l u, Real.sqrt (c * (s - l)) ≤ Real.sqrt (c * (u - l)) :=
    fun s hs ↦ Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 l) hc)

  have hint_f : ∀ s ∈ Icc l u, Integrable
      (fun z ↦ f s (fieldShift (c * (s - l)) x z)) (standardGaussianVector V) :=
    fun s hs ↦ integrable_fieldShift (hreg s hs).1.continuous hC (hf_bd s hs) hG _
      (hD s hs) x
  have hint_dt : Integrable (fun z ↦ dt r (fieldShift (c * (r - l)) x z))
      (standardGaussianVector V) :=
    integrable_fieldShift (hdt_cont r hr) hC (hdt_bd r hr) hG _ (hD r hr) x

  have hsplit : ∀ t ∈ Icc l u,
      (fun t ↦ gridHeat (c * (t - l)) (f t) x) t =
        (fun t ↦ (∫ z, (f t (fieldShift (c * (t - l)) x z) -
            f r (fieldShift (c * (t - l)) x z)) ∂standardGaussianVector V) +
          gridHeat (c * (t - l)) (f r) x) t := by
    intro t ht
    have h := integral_sub (hint_f t ht)
      (integrable_fieldShift (hreg r hr).1.continuous hC (hf_bd r hr) hG _ (hD t ht) x)
    show (∫ z, f t (fieldShift (c * (t - l)) x z) ∂standardGaussianVector V) =
      (∫ z, (f t (fieldShift (c * (t - l)) x z) -
          f r (fieldShift (c * (t - l)) x z)) ∂standardGaussianVector V) +
        ∫ z, f r (fieldShift (c * (t - l)) x z) ∂standardGaussianVector V
    rw [h]
    ring

  have hA : HasDerivWithinAt
      (fun t ↦ ∫ z, (f t (fieldShift (c * (t - l)) x z) -
          f r (fieldShift (c * (t - l)) x z)) ∂standardGaussianVector V)
      (gridHeat (c * (r - l)) (dt r) x) (Icc l u) r := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope : slope (fun t ↦ ∫ z, (f t (fieldShift (c * (t - l)) x z) -
          f r (fieldShift (c * (t - l)) x z)) ∂standardGaussianVector V) r =
        fun t ↦ ∫ z, (t - r)⁻¹ * (f t (fieldShift (c * (t - l)) x z) -
          f r (fieldShift (c * (t - l)) x z)) ∂standardGaussianVector V := by
      funext t
      simp only [slope_def_field, sub_self, integral_zero, sub_zero]
      rw [div_eq_inv_mul, integral_const_mul]
    rw [hslope]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ C * Real.exp (C * ‖x‖) * Real.exp ((C * Real.sqrt (c * (u - l))) * ‖z‖))
      ?_ ?_ ((hG V _).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_const.mul ((((hreg t ht.1).1.continuous.comp
        (continuous_fieldShift _ x)).sub
        ((hreg r hr).1.continuous.comp (continuous_fieldShift _ x))))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun z ↦ ?_
      have hmvt : ‖f t (fieldShift (c * (t - l)) x z) - f r (fieldShift (c * (t - l)) x z)‖ ≤
          (C * Real.exp (C * ‖fieldShift (c * (t - l)) x z‖)) * ‖t - r‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ f s (fieldShift (c * (t - l)) x z))
          (f' := fun s ↦ dt s (fieldShift (c * (t - l)) x z))
          (fun s hs ↦ hd s hs _) (fun s hs ↦ ?_) (convex_Icc l u) hr ht.1
        rw [Real.norm_eq_abs]
        exact hdt_bd s hs _
      have hne : ‖t - r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (fun h ↦ ht.2 (mem_singleton_iff.2 h)))
      have hK := majorant_le (D := Real.sqrt (c * (u - l))) hC
        (hD t ht.1) x z
      rw [norm_mul, norm_inv]
      calc ‖t - r‖⁻¹ * ‖f t (fieldShift (c * (t - l)) x z) - f r (fieldShift (c * (t - l)) x z)‖
          ≤ ‖t - r‖⁻¹ * ((C * Real.exp (C * ‖fieldShift (c * (t - l)) x z‖)) * ‖t - r‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (norm_nonneg _))
        _ = C * Real.exp (C * ‖fieldShift (c * (t - l)) x z‖) := by
            field_simp
        _ ≤ C * Real.exp (C * ‖x‖) * Real.exp ((C * Real.sqrt (c * (u - l))) * ‖z‖) := hK
    · exact ae_of_all _ fun z ↦
        tendsto_observable_slope hd hdcont hr x z

  have hB : HasDerivWithinAt (fun t ↦ gridHeat (c * (t - l)) (f r) x)
      (c * (gridHeat (c * (r - l)) (GRID0.fieldLaplacian (f r)) x / 2)) (Icc l u) r := by
    have hinner : HasDerivWithinAt (fun t : ℝ ↦ c * (t - l)) c (Icc l u) r := by
      have := ((hasDerivAt_id r).sub_const l).const_mul c
      simpa using this.hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ ↦ c * (t - l)) (Icc l u) (Ici 0) :=
      fun t ht ↦ mul_nonneg hc (sub_nonneg.2 ht.1)
    have h2 := hderiv.scomp r hinner hmaps
    rw [smul_eq_mul] at h2
    exact h2

  have hcomb := (hA.add hB)
  have hsum : gridHeat (c * (r - l)) (fun y ↦ dt r y + c / 2 * GRID0.fieldLaplacian (f r) y) x =
      gridHeat (c * (r - l)) (dt r) x +
        c * (gridHeat (c * (r - l)) (GRID0.fieldLaplacian (f r)) x / 2) := by
    show (∫ z, (dt r (fieldShift (c * (r - l)) x z) +
        c / 2 * GRID0.fieldLaplacian (f r) (fieldShift (c * (r - l)) x z))
          ∂standardGaussianVector V) =
      (∫ z, dt r (fieldShift (c * (r - l)) x z) ∂standardGaussianVector V) +
        c * ((∫ z, GRID0.fieldLaplacian (f r) (fieldShift (c * (r - l)) x z)
          ∂standardGaussianVector V) / 2)
    rw [integral_add hint_dt (hint_Δ.const_mul (c / 2)), integral_const_mul]
    ring
  exact (hcomb.congr (fun t ht ↦ hsplit t ht) (hsplit r hr)).congr_deriv hsum.symm
end

end SpinGlass.W.GK054
