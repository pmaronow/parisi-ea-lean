-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.LiminfLimsup

public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

theorem spectral_limit_from_oneSided_comparison
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {atom : Set X} (hatom : MeasurableSet atom)
    {D S : ℕ → X → ℝ} {f j : X → ℝ} {err : ℕ → ℝ}
    (hD : ∀ n, Measurable (D n)) (hS : ∀ n, Measurable (S n))
    (hf : Measurable f) (hj : Measurable j)
    (hbD : ∀ n x, |D n x| ≤ 1) (hbS : ∀ n x, |S n x| ≤ 1)
    (hDf : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (f x)))
    (hSj : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 (j x)))
    (hfj : ∀ x, f x ≤ j x)
    (hfatom : ∀ x, j x = f x → f x = atom.indicator (fun _ => (1 : ℝ)) x)
    (herror : Tendsto err atTop (𝓝 0))
    (hcomp : ∀ n, (∫ x, S n x ∂ρ) - (∫ x, D n x ∂ρ) ≤ err n) :
    Tendsto (fun n => ∫ x, D n x ∂ρ) atTop (𝓝 (ρ.real atom)) := by
  have hconstant : Integrable (fun _ : X => (1 : ℝ)) ρ := integrable_const 1
  have dLim := tendsto_integral_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (fun n => (hD n).aestronglyMeasurable) hconstant
    (fun n => Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hbD n x))
    (Eventually.of_forall hDf)
  have sLim := tendsto_integral_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (fun n => (hS n).aestronglyMeasurable) hconstant
    (fun n => Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hbS n x))
    (Eventually.of_forall hSj)
  have hiF : Integrable f ρ := hconstant.mono' hf.aestronglyMeasurable <|
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto (hDf x).abs (Eventually.of_forall (fun n => hbD n x))
  have hiJ : Integrable j ρ := hconstant.mono' hj.aestronglyMeasurable <|
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto (hSj x).abs (Eventually.of_forall (fun n => hbS n x))
  have hle := le_of_tendsto_of_tendsto (sLim.sub dLim) herror (Eventually.of_forall hcomp)
  have hz : ∫ x, j x - f x ∂ρ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => sub_nonneg.mpr (hfj x))
    rwa [integral_sub hiJ hiF]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sub_nonneg.mpr (hfj x)) (hiJ.sub hiF)).mp hz
  have hf_eq : f =ᵐ[ρ] atom.indicator (fun _ => (1 : ℝ)) := hae.mono fun x hx =>
    hfatom x (sub_eq_zero.mp hx)
  have ind : (fun _ : X => (1 : ℝ)) = 1 := rfl
  rwa [integral_congr_ae hf_eq, ind, integral_indicator_one hatom] at dLim

theorem distance_bound_of_summable_scale_errors {u err : ℕ → ℝ} {r m B : ℝ}
    (hu : Tendsto u atTop (𝓝 r)) (hse : Summable err) (he : ∀ n, 0 ≤ err n)
    (hstep : ∀ n, |u (n + 1) - u n| ≤ err n) (hanchor : |u 0 - m| ≤ B) :
    |r - m| ≤ B + ∑' n, err n := by
  have hpartial (n : ℕ) : |u n - m| ≤ B + ∑ k ∈ Finset.range n, err k := by
    induction n with
    | zero => simpa using hanchor
    | succ n ih =>
      calc
        |u (n + 1) - m| ≤ |u (n + 1) - u n| + |u n - m| := abs_sub_le _ _ _
        _ ≤ err n + (B + ∑ k ∈ Finset.range n, err k) := add_le_add (hstep n) ih
        _ = B + ∑ k ∈ Finset.range (n + 1), err k := by rw [Finset.sum_range_succ]; ring
  exact le_of_tendsto (hu.sub_const m).abs <| Eventually.of_forall fun n =>
    (hpartial n).trans (add_le_add_right (hse.sum_le_tsum _ (fun k _ => he k)) B)

theorem tsum_eq_top_of_positive_window_average {X : Type*} {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) {W : ℕ → Finset X} {a : ℝ}
    (hcard : Tendsto (fun m => ((W m).card : ℝ)) atTop atTop)
    (hmean : Tendsto (fun m => (∑ x ∈ W m, g x) / (W m).card) atTop (𝓝 a)) (ha : 0 < a) :
    ∑' x, ENNReal.ofReal (g x) = ∞ := by
  by_contra ht
  have hbound (m : ℕ) : (∑ x ∈ W m, g x) ≤ (∑' x, ENNReal.ofReal (g x)).toReal := by
    have hle : (∑ x ∈ W m, ENNReal.ofReal (g x)) ≤ ∑' x, ENNReal.ofReal (g x) :=
      ENNReal.sum_le_tsum (W m)
    have hreal := ENNReal.toReal_mono ht hle
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hg x)] at hreal
  have hT : Tendsto (fun m => (∑' x, ENNReal.ofReal (g x)).toReal / ((W m).card : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hcard
  have hle : ∀ᶠ m in atTop, (∑ x ∈ W m, g x) / (W m).card ≤
      (∑' x, ENNReal.ofReal (g x)).toReal / ((W m).card : ℝ) :=
    Eventually.of_forall fun m => div_le_div_of_nonneg_right (hbound m) (Nat.cast_nonneg _)
  exact ha.not_ge (le_of_tendsto_of_tendsto hmean hT hle)

theorem hasDerivAt_of_variance_concave_amplitude_convex {p : ℝ → ℝ} {lo x hi : ℝ}
    (hlo : 0 ≤ lo) (hxl : lo < x) (hxh : x < hi)
    (hc : ConcaveOn ℝ (Ioo lo hi) p)
    (ha : ConvexOn ℝ (Ioo (Real.sqrt lo) (Real.sqrt hi)) (fun u => p (u ^ 2))) :
    ∃ q, HasDerivAt p q x := by
  have hx : x ∈ interior (Ioo lo hi) := by simpa using (show x ∈ Ioo lo hi from ⟨hxl, hxh⟩)
  let r := -(derivWithin (-p) (Ioi x) x)
  let l := -(derivWithin (-p) (Iio x) x)
  have hr : HasDerivWithinAt p r (Ioi x) x := by
    simpa [r] using (hc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx).neg
  have hl : HasDerivWithinAt p l (Iio x) x := by
    simpa [l] using (hc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hx).neg
  have hrl : r ≤ l := neg_le_neg (hc.neg.leftDeriv_le_rightDeriv_of_mem_interior hx)
  let u := Real.sqrt x
  have hxpos := hlo.trans_lt hxl
  have hu : 0 < u := Real.sqrt_pos.2 hxpos
  have hu2 : u ^ 2 = x := Real.sq_sqrt hxpos.le
  have hua : u ∈ interior (Ioo (Real.sqrt lo) (Real.sqrt hi)) := by
    simpa using (show u ∈ Ioo (Real.sqrt lo) (Real.sqrt hi) from
      ⟨Real.sqrt_lt_sqrt hlo hxl, Real.sqrt_lt_sqrt hxpos.le hxh⟩)
  have hsq (T : Set ℝ) : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * u) T u :=
    (by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u).hasDerivWithinAt
  have rMap : MapsTo (fun y : ℝ => y ^ 2) (Ioi u) (Ioi x) := by
    intro y hy
    rw [mem_Ioi, ← hu2]
    exact pow_lt_pow_left₀ hy hu.le (by decide)
  have lMap : MapsTo (fun y : ℝ => y ^ 2) (Ioo 0 u) (Iio x) := by
    intro y hy
    rw [mem_Iio, ← hu2]
    exact pow_lt_pow_left₀ hy.2 hy.1.le (by decide)
  have hAmpR : HasDerivWithinAt (fun y : ℝ => p (y ^ 2)) (2 * u * r) (Ioi u) u := by
    simpa [Function.comp_def, smul_eq_mul] using hr.scomp_of_eq u (hsq _) rMap hu2.symm
  have hAmpL₀ : HasDerivWithinAt (fun y : ℝ => p (y ^ 2)) (2 * u * l) (Ioo 0 u) u := by
    simpa [Function.comp_def, smul_eq_mul] using hl.scomp_of_eq u (hsq _) lMap hu2.symm
  have hAmpL := hAmpL₀.mono_of_mem_nhdsWithin (s := Iio u) (by
    filter_upwards [self_mem_nhdsWithin (a := u) (s := Iio u),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu : Ioi (0 : ℝ) ∈ 𝓝 u)] with y hy hpos
    exact ⟨hpos, hy⟩)
  have hlr₀ := ha.leftDeriv_le_rightDeriv_of_mem_interior hua
  rw [hAmpL.derivWithin (uniqueDiffWithinAt_Iio u),
    hAmpR.derivWithin (uniqueDiffWithinAt_Ioi u)] at hlr₀
  have hlr := le_of_mul_le_mul_left hlr₀ (show 0 < 2 * u by positivity)
  have hEq := le_antisymm hlr hrl
  exact ⟨r, hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp (hEq ▸ hl),
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hr⟩⟩

theorem derivative_eq_of_concave_secant_limits {p : ℝ → ℝ} {pn : ℕ → ℝ → ℝ}
    {dn : ℕ → ℝ} {lo x hi d q : ℝ} (hxl : lo < x) (hxh : x < hi)
    (hcn : ∀ᶠ n in atTop, ConcaveOn ℝ (Ioo lo hi) (pn n))
    (hdn : ∀ᶠ n in atTop, HasDerivAt (pn n) (dn n) x)
    (hpn : ∀ y ∈ Ioo lo hi, Tendsto (fun n => pn n y) atTop (𝓝 (p y)))
    (hqlim : Tendsto dn atTop (𝓝 q)) (hd : HasDerivAt p d x) :
    q = d := by
  have hx : x ∈ Ioo lo hi := ⟨hxl, hxh⟩
  have hsl (y : ℝ) (hy : y ∈ Ioo lo hi) :
      Tendsto (fun n => slope (pn n) x y) atTop (𝓝 (slope p x y)) := by
    simp only [slope_def_field]
    exact ((hpn y hy).sub (hpn x hx)).div_const _
  have hright (y : ℝ) (hy : y ∈ Ioo lo hi) (hxy : x < y) : slope p x y ≤ q := by
    apply le_of_tendsto_of_tendsto (hsl y hy) hqlim
    filter_upwards [hcn, hdn] with n hcn' hdn'
    have h := hcn'.neg.le_slope_of_hasDerivAt hx hy hxy hdn'.neg
    simpa only [slope_neg_fun, Pi.neg_apply, neg_le_neg_iff] using h
  have hleft (y : ℝ) (hy : y ∈ Ioo lo hi) (hyx : y < x) : q ≤ slope p x y := by
    apply le_of_tendsto_of_tendsto hqlim (hsl y hy)
    filter_upwards [hcn, hdn] with n hcn' hdn'
    have h := hcn'.neg.slope_le_of_hasDerivAt hy hx hyx hdn'.neg
    rw [slope_comm (-pn n)] at h
    simpa only [slope_neg_fun, Pi.neg_apply, neg_le_neg_iff] using h
  have hs := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  have hr := le_of_tendsto hs.2 (by
    filter_upwards [self_mem_nhdsWithin (a := x) (s := Ioi x),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxh)] with y hxy hyhi
    exact hright y ⟨hxl.trans hxy, hyhi⟩ hxy)
  have hl := ge_of_tendsto hs.1 (by
    filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxl)] with y hyx hylo
    exact hleft y ⟨hylo, hyx.trans hxh⟩ hyx)
  exact le_antisymm hl hr

end SpinGlass
