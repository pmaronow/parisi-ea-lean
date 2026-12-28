-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus

@[expose] public section

namespace SpinGlass.W.WIT008

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

theorem integrable_bdd_affine {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (b s : ℝ) : Integrable (fun z : ℝ => g (b + s * z)) standardNormal := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have hc : Continuous (fun z : ℝ => g (b + s * z)) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable C ?_
  exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hC (b + s * z)

private theorem integrable_standardNormal_abs' :
    Integrable (fun z : ℝ => |z|) standardNormal := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  simpa only [Real.norm_eq_abs, id_eq, standardNormal] using h.norm

theorem integrable_lip_affine {f f₁ : ℝ → ℝ} {C₁ : ℝ} (hf : ∀ y, HasDerivAt f (f₁ y) y)
    (h₁ : ∀ y, |f₁ y| ≤ C₁) (b s : ℝ) :
    Integrable (fun z : ℝ => f (b + s * z)) standardNormal := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hbound : Integrable (fun z : ℝ => |f b| + |z| * (C₁ * |s|)) standardNormal :=
    (integrable_const _).add (integrable_standardNormal_abs'.mul_const _)
  apply hbound.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  refine ae_of_all _ fun z => ?_
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := f) (f' := f₁)
    (C := C₁) (fun y _ => (hf y).hasDerivWithinAt)
    (fun y _ => by simpa only [Real.norm_eq_abs] using h₁ y) convex_univ (mem_univ b)
    (mem_univ (b + s * z))
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] at hlip
  have hsplit := abs_add_le (f (b + s * z) - f b) (f b)
  rw [sub_add_cancel] at hsplit
  rw [Real.norm_eq_abs]
  have hC : |f (b + s * z) - f b| ≤ C₁ * (|s| * |z|) := hlip
  calc |f (b + s * z)| ≤ |f (b + s * z) - f b| + |f b| := hsplit
    _ ≤ C₁ * (|s| * |z|) + |f b| := by linarith
    _ = |f b| + |z| * (C₁ * |s|) := by ring

theorem exists_secant_eq {f f₁ : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f₁ y) y) (p q : ℝ)
    (hpq : p ≠ q) : ∃ ξ, min p q < ξ ∧ ξ < max p q ∧ f₁ ξ = (f p - f q) / (p - q) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  rcases lt_or_gt_of_ne hpq with h | h
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope f f₁ h hfc.continuousOn
      (fun y _ => hf y)
    refine ⟨ξ, ?_, ?_, ?_⟩
    · rw [min_eq_left h.le]; exact hξ.1
    · rw [max_eq_right h.le]; exact hξ.2
    · rw [hd, show q - p = -(p - q) by ring, show f q - f p = -(f p - f q) by ring,
        neg_div_neg_eq]
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope f f₁ h hfc.continuousOn
      (fun y _ => hf y)
    refine ⟨ξ, ?_, ?_, ?_⟩
    · rw [min_eq_right h.le]; exact hξ.1
    · rw [max_eq_left h.le]; exact hξ.2
    · rw [hd]

theorem abs_secant_le {f f₁ : ℝ → ℝ} {C : ℝ} (hf : ∀ y, HasDerivAt f (f₁ y) y)
    (h₁ : ∀ y, |f₁ y| ≤ C) (p q : ℝ) : |(f p - f q) / (p - q)| ≤ C := by
  by_cases hpq : p = q
  · rw [hpq]
    simp only [sub_self, div_zero, abs_zero]
    exact (abs_nonneg _).trans (h₁ 0)
  · obtain ⟨ξ, -, -, hξ⟩ := exists_secant_eq hf p q hpq
    rw [← hξ]
    exact h₁ ξ

theorem tendsto_secant {f f₁ : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f₁ y) y) {r : ℝ}
    (hc : ContinuousAt f₁ r) {l : Filter ℝ} {p q : ℝ → ℝ} (hp : Tendsto p l (𝓝 r))
    (hq : Tendsto q l (𝓝 r)) (hne : ∀ᶠ u in l, p u ≠ q u) :
    Tendsto (fun u => (f (p u) - f (q u)) / (p u - q u)) l (𝓝 (f₁ r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc ε hε
  filter_upwards [Metric.tendsto_nhds.1 hp δ hδ, Metric.tendsto_nhds.1 hq δ hδ, hne]
    with u hpu hqu hpqu
  obtain ⟨ξ, hmin, hmax, hξ⟩ := exists_secant_eq hf (p u) (q u) hpqu
  rw [Real.dist_eq, abs_lt] at hpu hqu
  have hlo : r - δ < min (p u) (q u) := lt_min (by linarith [hpu.1]) (by linarith [hqu.1])
  have hhi : max (p u) (q u) < r + δ := max_lt (by linarith [hpu.2]) (by linarith [hqu.2])
  have hξball : dist ξ r < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [← hξ]
  exact hball hξball

theorem main : SpinGlass.BP.WIT.DriftedHeatDerivative := by
  unfold SpinGlass.BP.WIT.DriftedHeatDerivative
  intro f f₁ f₂ C₁ C₂ hf hf₁ hf₂c h₁ h₂ a x d hd
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.2 fun y => (hf₁ y).continuousAt
  have hf1' : deriv f = f₁ := funext fun y => (hf y).deriv
  have hf2' : deriv f₁ = f₂ := funext fun y => (hf₁ y).deriv

  have hK : HasDerivWithinAt (fun u => scalarGaussianHeat f u (x + a * d))
      (scalarGaussianHeat f₂ d (x + a * d) / 2) (Ici 0) d := by
    have hdiff : Differentiable ℝ f := fun y => (hf y).differentiableAt
    have hdf : Differentiable ℝ (deriv f) := by
      rw [hf1']; exact fun y => (hf₁ y).differentiableAt
    have hddf : Continuous (deriv (deriv f)) := by
      rw [hf1', hf2']; exact hf₂c
    have hb1 : ∀ y, |deriv f y| ≤ C₁ := by rw [hf1']; exact h₁
    have hb2 : ∀ y, |deriv (deriv f) y| ≤ C₂ := by rw [hf1', hf2']; exact h₂
    have key := hasDerivWithinAt_scalarGaussianHeat_variance hdiff hdf hddf hb1 hb2
      (x + a * d) hd
    rw [hf1', hf2'] at key
    exact key

  have hD : HasDerivWithinAt
      (fun u => scalarGaussianHeat f u (x + a * u) - scalarGaussianHeat f u (x + a * d))
      (a * scalarGaussianHeat f₁ d (x + a * d)) (Ici 0) d := by
    by_cases ha : a = 0
    · subst ha
      have hfun0 : (fun u : ℝ => scalarGaussianHeat f u (x + 0 * u) -
          scalarGaussianHeat f u (x + 0 * d)) = fun _ => (0 : ℝ) := by
        funext u; simp
      rw [hfun0, zero_mul]
      exact hasDerivWithinAt_const d (Ici 0) (0 : ℝ)
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hrepr : ∀ u : ℝ,
          (u - d)⁻¹ * (scalarGaussianHeat f u (x + a * u) - scalarGaussianHeat f u (x + a * d))
            = ∫ z, (u - d)⁻¹ * (f (x + a * u + Real.sqrt u * z) -
                f (x + a * d + Real.sqrt u * z)) ∂standardNormal := by
        intro u
        unfold scalarGaussianHeat
        rw [← integral_sub (integrable_lip_affine hf h₁ _ _)
          (integrable_lip_affine hf h₁ _ _), ← integral_const_mul]
      have hg_eq : ∀ u z : ℝ, (u - d)⁻¹ * (f (x + a * u + Real.sqrt u * z) -
          f (x + a * d + Real.sqrt u * z)) = a * ((f (x + a * u + Real.sqrt u * z) -
          f (x + a * d + Real.sqrt u * z)) / ((x + a * u + Real.sqrt u * z) -
          (x + a * d + Real.sqrt u * z))) := by
        intro u z
        have hsub : (x + a * u + Real.sqrt u * z) - (x + a * d + Real.sqrt u * z)
            = a * (u - d) := by ring
        rw [hsub, ← mul_div_assoc, mul_div_mul_left _ _ ha, div_eq_inv_mul]
      have hlim : Tendsto (fun u : ℝ => ∫ z, (u - d)⁻¹ * (f (x + a * u + Real.sqrt u * z) -
          f (x + a * d + Real.sqrt u * z)) ∂standardNormal)
          (𝓝[Ici 0 \ {d}] d)
          (𝓝 (∫ z, a * f₁ (x + a * d + Real.sqrt d * z) ∂standardNormal)) := by
        apply tendsto_integral_filter_of_dominated_convergence (fun _ => |a| * C₁)
        · exact Eventually.of_forall fun u => Continuous.aestronglyMeasurable (by fun_prop)
        · have hev : ∀ᶠ u in 𝓝[Ici 0 \ {d}] d, u ≠ d :=
            eventually_nhdsWithin_of_forall fun u hu => hu.2
          filter_upwards [hev] with u hu
          refine ae_of_all _ fun z => ?_
          rw [hg_eq u z, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_secant_le hf h₁ _ _) (abs_nonneg a)
        · exact integrable_const _
        · refine ae_of_all _ fun z => ?_
          have hp : Tendsto (fun u : ℝ => x + a * u + Real.sqrt u * z) (𝓝[Ici 0 \ {d}] d)
              (𝓝 (x + a * d + Real.sqrt d * z)) :=
            ((by fun_prop : Continuous fun u : ℝ => x + a * u + Real.sqrt u * z).tendsto d
              ).mono_left nhdsWithin_le_nhds
          have hq : Tendsto (fun u : ℝ => x + a * d + Real.sqrt u * z) (𝓝[Ici 0 \ {d}] d)
              (𝓝 (x + a * d + Real.sqrt d * z)) :=
            ((by fun_prop : Continuous fun u : ℝ => x + a * d + Real.sqrt u * z).tendsto d
              ).mono_left nhdsWithin_le_nhds
          have hne : ∀ᶠ u in 𝓝[Ici 0 \ {d}] d,
              x + a * u + Real.sqrt u * z ≠ x + a * d + Real.sqrt u * z := by
            have hev : ∀ᶠ u in 𝓝[Ici 0 \ {d}] d, u ≠ d :=
              eventually_nhdsWithin_of_forall fun u hu => hu.2
            filter_upwards [hev] with u hu heq
            have h0 : a * (u - d) = 0 := by linear_combination heq
            rcases mul_eq_zero.1 h0 with h | h
            · exact ha h
            · exact hu (sub_eq_zero.1 h)
          have hsec := (tendsto_secant hf (r := x + a * d + Real.sqrt d * z) (hf₁c.continuousAt)
            hp hq hne).const_mul a
          exact Tendsto.congr (fun u => (hg_eq u z).symm) hsec
      have hval : (∫ z, a * f₁ (x + a * d + Real.sqrt d * z) ∂standardNormal) =
          a * scalarGaussianHeat f₁ d (x + a * d) := by
        unfold scalarGaussianHeat
        exact integral_const_mul _ _
      rw [hval] at hlim
      refine Tendsto.congr (fun u => ?_) (Tendsto.congr (fun u => (hrepr u).symm) hlim)
      simp [slope, smul_eq_mul]

  have hlin : scalarGaussianHeat (fun y => f₂ y / 2 + a * f₁ y) d (x + a * d) =
      a * scalarGaussianHeat f₁ d (x + a * d) + scalarGaussianHeat f₂ d (x + a * d) / 2 := by
    have hI2 : Integrable (fun z : ℝ => f₂ (x + a * d + Real.sqrt d * z) / 2) standardNormal :=
      (integrable_bdd_affine hf₂c h₂ _ _).div_const 2
    have hI1 : Integrable (fun z : ℝ => a * f₁ (x + a * d + Real.sqrt d * z)) standardNormal :=
      (integrable_bdd_affine hf₁c h₁ _ _).const_mul a
    unfold scalarGaussianHeat
    rw [integral_add hI2 hI1, integral_const_mul, integral_div]
    ring
  have hsum := hD.add hK
  have hfun : (fun u => scalarGaussianHeat f u (x + a * u)) = fun u =>
      (scalarGaussianHeat f u (x + a * u) - scalarGaussianHeat f u (x + a * d)) +
        scalarGaussianHeat f u (x + a * d) := by
    funext u; ring
  rw [hlin, hfun]
  exact hsum

end

end SpinGlass.W.WIT008
