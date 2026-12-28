-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK048

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Classical

noncomputable section

instance standardNormal_isProbabilityMeasure' : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

theorem cumulative_nonneg (ν : SpinGlass.OrderParameter) (q : ℝ) :
    0 ≤ SpinGlass.cumulative ν q :=
  ENNReal.toReal_nonneg

def tailMass (V : Type) [Fintype V] (A : ℝ) : ℝ :=
  ∫ w, Real.exp (-A * ‖w‖) ∂(SpinGlass.standardGaussianVector V)

theorem tailMass_pos (hGE : SpinGlass.BP.GK.GaussianExponentialMoment) (V : Type) [Fintype V]
    (A : ℝ) : 0 < tailMass V A := by
  unfold tailMass
  have hi : Integrable (fun w : V → ℝ ↦ Real.exp (-A * ‖w‖)) (SpinGlass.standardGaussianVector V) :=
    hGE V (-A)
  rw [integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le) hi]
  have hsupp : Function.support (fun w : V → ℝ ↦ Real.exp (-A * ‖w‖)) = univ := by
    ext w
    simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  norm_num

theorem tailMass_zero (V : Type) [Fintype V] : tailMass V 0 = 1 := by
  unfold tailMass
  simp

def gridK (V : Type) [Fintype V] : ℝ≥0 :=
  (Fintype.card (SpinGlass.Bond V) : ℝ≥0) + Fintype.card V

theorem lip_field {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter)
    (hLip : ∀ c levels, SpinGlass.BP.GK.GridValueLipschitz V c ν levels)
    (c : ℝ) (levels : List ℝ) (b : SpinGlass.Bond V → ℝ) :
    LipschitzWith (gridK V) (fun y : V → ℝ ↦ SpinGlass.finiteGridValue b c ν levels y) := by
  have h : LipschitzWith (gridK V)
      (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) ↦ SpinGlass.finiteGridValue bx.1 c ν levels bx.2) :=
    (hLip c levels).1
  have h2 := h.comp (LipschitzWith.prodMk_left (α := SpinGlass.Bond V → ℝ) (β := V → ℝ) b)
  rw [mul_one] at h2
  exact h2

theorem increment_bound {V : Type} [Fintype V] (N : (V → ℝ) → ℝ) (Kn : ℝ≥0)
    (hN : LipschitzWith Kn N) (x z : V → ℝ) (s B : ℝ) (hs : 0 ≤ s) (hsB : s ≤ B) :
    |N (fun i ↦ x i + s * z i) - N x| ≤ (Kn : ℝ) * B * ‖z‖ := by
  have h1 : dist (N (fun i ↦ x i + s * z i)) (N x) ≤ (Kn : ℝ) * dist (fun i ↦ x i + s * z i) x :=
    hN.dist_le_mul _ _
  rw [Real.dist_eq, dist_eq_norm] at h1
  have hvec : (fun i ↦ x i + s * z i) - x = s • z := by
    funext i
    simp [smul_eq_mul]
  rw [hvec, norm_smul, Real.norm_of_nonneg hs] at h1
  have hK : (0 : ℝ) ≤ (Kn : ℝ) := NNReal.coe_nonneg Kn
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h2 : (Kn : ℝ) * (s * ‖z‖) ≤ (Kn : ℝ) * B * ‖z‖ := by
    have h3 := mul_nonneg (mul_nonneg hK hz) (sub_nonneg.2 hsB)
    nlinarith
  exact h1.trans h2

theorem weight_le {V : Type} [Fintype V] (hGE : SpinGlass.BP.GK.GaussianExponentialMoment)
    (N : (V → ℝ) → ℝ) (Kn : ℝ≥0) (hN : LipschitzWith Kn N) {a : ℝ} (ha : 0 ≤ a)
    {ρ B : ℝ} (hB : 0 ≤ B) (hρ : Real.sqrt ρ ≤ B) (x : V → ℝ) (curr : ℝ)
    (hcurr : curr = if 0 < a then a⁻¹ * Real.log (SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * N y)) x)
      else SpinGlass.gridHeat ρ N x) (w : V → ℝ) :
    Real.exp (a * (N (fun i ↦ x i + Real.sqrt ρ * w i) - curr)) ≤
      Real.exp (a * (Kn : ℝ) * B * ‖w‖) / tailMass V (a * (Kn : ℝ) * B) := by
  have hs : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hK : (0 : ℝ) ≤ (Kn : ℝ) := NNReal.coe_nonneg Kn
  have hA : 0 ≤ a * (Kn : ℝ) * B := mul_nonneg (mul_nonneg ha hK) hB

  have hD : ∀ z : V → ℝ, -(a * (Kn : ℝ) * B) * ‖z‖ ≤
      a * (N (fun i ↦ x i + Real.sqrt ρ * z i) - N x) ∧
      a * (N (fun i ↦ x i + Real.sqrt ρ * z i) - N x) ≤ a * (Kn : ℝ) * B * ‖z‖ := by
    intro z
    have h := abs_le.1 (increment_bound N Kn hN x z (Real.sqrt ρ) B hs hρ)
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    constructor <;> nlinarith [h.1, h.2, mul_nonneg ha (mul_nonneg hK hB)]
  have hcont : Continuous (fun z : V → ℝ ↦ N (fun i ↦ x i + Real.sqrt ρ * z i)) := by
    have hsh : Continuous (fun z : V → ℝ ↦ (fun i ↦ x i + Real.sqrt ρ * z i)) :=
      continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
    exact hN.continuous.comp hsh
  rcases ha.eq_or_lt with ha0 | hapos
  ·
    subst ha0
    simp [tailMass_zero]
  · have hcurr' : curr = a⁻¹ * Real.log (SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * N y)) x) := by
      rw [hcurr]
      simp only [hapos, ↓reduceIte]

    set I : ℝ := ∫ z, Real.exp (a * (N (fun i ↦ x i + Real.sqrt ρ * z i) - N x)) ∂(SpinGlass.standardGaussianVector V)
      with hI_def
    have hgInt : Integrable (fun z : V → ℝ ↦ Real.exp (a * (N (fun i ↦ x i + Real.sqrt ρ * z i) - N x)))
        (SpinGlass.standardGaussianVector V) := by
      refine Integrable.mono' (hGE V (a * (Kn : ℝ) * B)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul (hcont.sub continuous_const))).aestronglyMeasurable
      · refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (hD z).2
    have hI : tailMass V (a * (Kn : ℝ) * B) ≤ I := by
      unfold tailMass
      refine integral_mono (hGE V (-(a * (Kn : ℝ) * B))) hgInt fun z ↦ ?_
      exact Real.exp_le_exp.2 (hD z).1
    have hIpos : 0 < I := (tailMass_pos hGE V _).trans_le hI

    have hH : SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * N y)) x = Real.exp (a * N x) * I := by
      unfold SpinGlass.gridHeat
      have hpt : ∀ z : V → ℝ, Real.exp (a * N (fun i ↦ x i + Real.sqrt ρ * z i)) =
          Real.exp (a * N x) * Real.exp (a * (N (fun i ↦ x i + Real.sqrt ρ * z i) - N x)) := by
        intro z
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hI_def, ← integral_const_mul]
      congr 1
      funext z
      exact hpt z
    have hlog : Real.log (SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * N y)) x) = a * N x + Real.log I := by
      rw [hH, Real.log_mul (Real.exp_pos _).ne' hIpos.ne', Real.log_exp]
    have hcurr'' : a * (N (fun i ↦ x i + Real.sqrt ρ * w i) - curr) =
        a * (N (fun i ↦ x i + Real.sqrt ρ * w i) - N x) - Real.log I := by
      rw [hcurr', hlog]
      field_simp
      ring
    rw [hcurr'', Real.exp_sub, Real.exp_log hIpos]
    apply div_le_div₀ (Real.exp_pos _).le
    · exact Real.exp_le_exp.2 (hD w).2
    · exact tailMass_pos hGE V _
    · exact hI

def tiltIntegrand {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter) (q r : ℝ) (tail : List ℝ)
    (f : (ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) × (V → ℝ) → ℝ)
    (z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) (w : V → ℝ) : ℝ :=
  Real.exp (SpinGlass.cumulative ν q *
      (SpinGlass.finiteGridValue z.2.1 z.1 ν (r :: tail)
          (fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i) -
        SpinGlass.finiteGridValue z.2.1 z.1 ν (q :: r :: tail) z.2.2)) *
    f (z, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)

theorem tiltIntegrand_continuousOn {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter)
    (q r : ℝ) (tail : List ℝ)
    (hVar : ∀ levels, SpinGlass.BP.GK.GridValueVarianceRegularity V ν levels)
    (f : (ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) × (V → ℝ) → ℝ)
    (hf : ContinuousOn f ((Ici (0 : ℝ) ×ˢ univ) ×ˢ univ)) (w : V → ℝ) :
    ContinuousOn (fun z ↦ tiltIntegrand ν q r tail f z w) (Ici (0 : ℝ) ×ˢ univ) := by
  have hUn : ContinuousOn (fun p : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      SpinGlass.finiteGridValue p.2.1 p.1 ν (r :: tail) p.2.2) (Ici 0 ×ˢ univ) :=
    (hVar (r :: tail)).1
  have hUc : ContinuousOn (fun p : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      SpinGlass.finiteGridValue p.2.1 p.1 ν (q :: r :: tail) p.2.2) (Ici 0 ×ˢ univ) :=
    (hVar (q :: r :: tail)).1
  have hsh : Continuous (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      (fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) := by
    fun_prop
  have hφ : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      ((z.1, (z.2.1, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) :
        ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)))) (Ici 0 ×ˢ univ) := by
    apply Continuous.continuousOn
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hsh)
  have hφmaps : MapsTo (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      ((z.1, (z.2.1, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) :
        ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))))
      (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hN : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      SpinGlass.finiteGridValue z.2.1 z.1 ν (r :: tail)
        (fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) (Ici 0 ×ˢ univ) :=
    hUn.comp hφ hφmaps
  have hC : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      SpinGlass.finiteGridValue z.2.1 z.1 ν (q :: r :: tail) z.2.2) (Ici 0 ×ˢ univ) := hUc
  have hψ : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      (z, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) (Ici 0 ×ˢ univ) := by
    apply Continuous.continuousOn
    exact continuous_id.prodMk hsh
  have hψmaps : MapsTo (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      (z, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i))
      (Ici 0 ×ˢ univ) ((Ici 0 ×ˢ univ) ×ˢ univ) :=
    fun z hz ↦ ⟨hz, mem_univ _⟩
  have hF : ContinuousOn (fun z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ)) ↦
      f (z, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) (Ici 0 ×ˢ univ) :=
    hf.comp hψ hψmaps
  exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hN.sub hC))).mul hF

theorem tiltIntegrand_continuous_w {V : Type} [Fintype V] (ν : SpinGlass.OrderParameter)
    (hLip : ∀ c levels, SpinGlass.BP.GK.GridValueLipschitz V c ν levels)
    (q r : ℝ) (tail : List ℝ)
    (f : (ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) × (V → ℝ) → ℝ)
    (hf : ContinuousOn f ((Ici (0 : ℝ) ×ˢ univ) ×ˢ univ))
    (z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) (hz : z ∈ Ici (0 : ℝ) ×ˢ univ) :
    Continuous (fun w ↦ tiltIntegrand ν q r tail f z w) := by
  have hsh : Continuous (fun w : V → ℝ ↦ (fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i)) :=
    continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
  have hNc : Continuous (fun y : V → ℝ ↦ SpinGlass.finiteGridValue z.2.1 z.1 ν (r :: tail) y) :=
    (lip_field ν hLip z.1 (r :: tail) z.2.1).continuous
  have hslice : Continuous (fun y : V → ℝ ↦ f (z, y)) := by
    apply continuousOn_univ.1
    exact hf.comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun y _ ↦ ⟨hz, mem_univ _⟩)
  unfold tiltIntegrand
  refine (Real.continuous_exp.comp (continuous_const.mul ((hNc.comp hsh).sub continuous_const))).mul ?_
  exact hslice.comp hsh

def tiltCoef (ν : SpinGlass.OrderParameter) (q r R : ℝ) (V : Type) [Fintype V] : ℝ :=
  SpinGlass.cumulative ν q * (gridK V : ℝ) * Real.sqrt (R * |r - q|)

theorem tiltIntegrand_bound {V : Type} [Fintype V] (hGE : SpinGlass.BP.GK.GaussianExponentialMoment)
    (ν : SpinGlass.OrderParameter)
    (hLip : ∀ c levels, SpinGlass.BP.GK.GridValueLipschitz V c ν levels) (q r : ℝ) (tail : List ℝ) (R M : ℝ) (hM0 : 0 ≤ M)
    (f : (ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) × (V → ℝ) → ℝ)
    (hM : ∀ p ∈ (Ici (0 : ℝ) ×ˢ univ) ×ˢ univ, |f p| ≤ M)
    (z : ℝ × ((SpinGlass.Bond V → ℝ) × (V → ℝ))) (hz0 : 0 ≤ z.1) (hzR : z.1 ≤ R)
    (w : V → ℝ) :
    ‖tiltIntegrand ν q r tail f z w‖ ≤
      Real.exp (tiltCoef ν q r R V * ‖w‖) / tailMass V (tiltCoef ν q r R V) * M := by
  have hB : 0 ≤ Real.sqrt (R * |r - q|) := Real.sqrt_nonneg _
  have hρ : Real.sqrt (z.1 * (r - q)) ≤ Real.sqrt (R * |r - q|) := by
    apply Real.sqrt_le_sqrt
    have h1 : z.1 * (r - q) ≤ z.1 * |r - q| := mul_le_mul_of_nonneg_left (le_abs_self _) hz0
    have h2 : z.1 * |r - q| ≤ R * |r - q| := mul_le_mul_of_nonneg_right hzR (abs_nonneg _)
    exact h1.trans h2
  have hw := weight_le hGE (fun y ↦ SpinGlass.finiteGridValue z.2.1 z.1 ν (r :: tail) y) (gridK V)
    (lip_field ν hLip z.1 (r :: tail) z.2.1) (cumulative_nonneg ν q) hB hρ z.2.2
    (SpinGlass.finiteGridValue z.2.1 z.1 ν (q :: r :: tail) z.2.2) (by rfl) w
  have hp : (z, fun i ↦ z.2.2 i + Real.sqrt (z.1 * (r - q)) * w i) ∈ (Ici (0 : ℝ) ×ˢ univ) ×ˢ univ :=
    ⟨⟨hz0, mem_univ _⟩, mem_univ _⟩
  have hfb := hM _ hp
  unfold tiltIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  unfold tiltCoef
  refine le_trans (mul_le_mul_of_nonneg_left hfb (Real.exp_nonneg _)) ?_
  exact mul_le_mul_of_nonneg_right hw hM0

theorem main : SpinGlass.BP.GK.TiltedStepContinuous := by
  intro hGE V hVfin ν hLip hVar q r tail f hf hfb
  obtain ⟨M, hM⟩ := hfb
  intro z0 hz0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (z0, (0 : V → ℝ)) ⟨hz0, mem_univ _⟩)
  have hR : ∀ᶠ z in 𝓝 z0, z.1 < z0.1 + 1 :=
    (continuous_fst.tendsto z0).eventually (gt_mem_nhds (lt_add_one z0.1))
  show ContinuousWithinAt (fun z ↦ ∫ w, tiltIntegrand ν q r tail f z w ∂(SpinGlass.standardGaussianVector V))
    (Ici 0 ×ˢ univ) z0
  refine continuousWithinAt_of_dominated (bound := fun w ↦
      Real.exp (tiltCoef ν q r (z0.1 + 1) V * ‖w‖) / tailMass V (tiltCoef ν q r (z0.1 + 1) V) * M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (tiltIntegrand_continuous_w ν hLip q r tail f hf z hz).aestronglyMeasurable
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hR, self_mem_nhdsWithin] with z hzR hzS
    refine ae_of_all _ fun w ↦ ?_
    exact tiltIntegrand_bound hGE ν hLip q r tail (z0.1 + 1) M hM0 f hM z hzS.1 hzR.le w
  · exact (((hGE V _).div_const _).mul_const M)
  · refine ae_of_all _ fun w ↦ ?_
    exact tiltIntegrand_continuousOn ν q r tail hVar f hf w z0 hz0

end

end SpinGlass.W.GK048
