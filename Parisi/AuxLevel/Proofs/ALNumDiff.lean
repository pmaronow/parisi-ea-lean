module
public import Parisi.AuxLevel.Statements.Regularity

open MeasureTheory Filter Topology
open scoped ContDiff
open Parisi.Spatial

noncomputable section

namespace Parisi.AuxLevel.Proofs

variable {d : Dim} {L : Side}

private def alndDer (a : ℝ) (f : Vec d L → ℝ) (i j : Torus d L) (x : Vec d L)
    (t : ℝ) (y : Vec d L) : ℝ :=
  alW a f (alLine x j t) y * (a * alD f j (alStep (alLine x j t) y)) *
      alD f i (alStep (alLine x j t) y) +
    alW a f (alLine x j t) y * alDD f i j (alStep (alLine x j t) y)

private theorem alnd_line_zero (x : Vec d L) (j : Torus d L) : alLine x j 0 = x := by
  simp [alLine]

private theorem alnd_step_line (x y : Vec d L) (j : Torus d L) (t : ℝ) :
    alStep (alLine x j t) y = (x + Real.sqrt (delta d) • y) + t • (Pi.single j (1 : ℝ) : Vec d L) := by
  funext k
  simp [alStep, alLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem alnd_step_hasDerivAt (x y : Vec d L) (j : Torus d L) (t : ℝ) :
    HasDerivAt (fun s => alStep (alLine x j s) y) (Pi.single j (1 : ℝ) : Vec d L) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x + Real.sqrt (delta d) • y) + s • (Pi.single j (1 : ℝ) : Vec d L))
      (Pi.single j (1 : ℝ) : Vec d L) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ) : Vec d L)).const_add
      (x + Real.sqrt (delta d) • y)
  have h2 : (fun s => alStep (alLine x j s) y) =
      fun s : ℝ => (x + Real.sqrt (delta d) • y) + s • (Pi.single j (1 : ℝ) : Vec d L) :=
    funext fun s => alnd_step_line x y j s
  rw [h2]
  exact h1

private theorem alnd_cont_step (u : Vec d L) : Continuous (fun y : Vec d L => alStep u y) := by
  exact continuous_pi fun k => continuous_const.add (continuous_const.mul (continuous_apply k))

private theorem alnd_cont_W (a : ℝ) (f : Vec d L → ℝ) (hf : Continuous f) (u : Vec d L) :
    Continuous (fun y : Vec d L => alW a f u y) :=
  Real.continuous_exp.comp (continuous_const.mul (hf.comp (alnd_cont_step u)))

private theorem alnd_cont_D (f : Vec d L → ℝ) (hD : Continuous (fderiv ℝ f)) (i : Torus d L)
    (u : Vec d L) : Continuous (fun y : Vec d L => alD f i (alStep u y)) :=
  (hD.comp (alnd_cont_step u)).clm_apply continuous_const

private theorem alnd_cont_DD (f : Vec d L → ℝ) (hDD : Continuous (fderiv ℝ (fderiv ℝ f)))
    (i j : Torus d L) (u : Vec d L) :
    Continuous (fun y : Vec d L => alDD f i j (alStep u y)) :=
  ((hDD.comp (alnd_cont_step u)).clm_apply continuous_const).clm_apply continuous_const

private theorem alnd_cont_der (a : ℝ) (f : Vec d L → ℝ) (hf : Continuous f)
    (hD : Continuous (fderiv ℝ f)) (hDD : Continuous (fderiv ℝ (fderiv ℝ f)))
    (i j : Torus d L) (x : Vec d L) (t : ℝ) :
    Continuous (fun y : Vec d L => alndDer a f i j x t y) := by
  unfold alndDer
  exact (((alnd_cont_W a f hf _).mul (continuous_const.mul (alnd_cont_D f hD j _))).mul
      (alnd_cont_D f hD i _)).add ((alnd_cont_W a f hf _).mul (alnd_cont_DD f hDD i j _))

private theorem alnd_pt (a : ℝ) (f : Vec d L → ℝ) (hf : ContDiff ℝ ∞ f) (i j : Torus d L)
    (x y : Vec d L) (t : ℝ) :
    HasDerivAt (fun s => alW a f (alLine x j s) y * alD f i (alStep (alLine x j s) y))
      (alndDer a f i j x t y) t := by
  have hf0 : Differentiable ℝ f := hf.differentiable (by simp)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  have hD0 : Differentiable ℝ (fderiv ℝ f) := hD1.differentiable one_ne_zero
  have hs := alnd_step_hasDerivAt x y j t
  have hfp : HasDerivAt (fun s => f (alStep (alLine x j s) y))
      (alD f j (alStep (alLine x j t) y)) t :=
    (hf0 (alStep (alLine x j t) y)).hasFDerivAt.comp_hasDerivAt t hs
  have hW : HasDerivAt (fun s => alW a f (alLine x j s) y)
      (alW a f (alLine x j t) y * (a * alD f j (alStep (alLine x j t) y))) t := by
    unfold alW
    exact hfp.const_mul a |>.exp
  have hGp : HasDerivAt (fun s => fderiv ℝ f (alStep (alLine x j s) y))
      (fderiv ℝ (fderiv ℝ f) (alStep (alLine x j t) y) (Pi.single j (1 : ℝ) : Vec d L)) t :=
    (hD0 (alStep (alLine x j t) y)).hasFDerivAt.comp_hasDerivAt t hs
  have hh : HasDerivAt (fun s => alD f i (alStep (alLine x j s) y))
      (alDD f i j (alStep (alLine x j t) y)) t := by
    have h := hGp.clm_apply (hasDerivAt_const t (Pi.single i (1 : ℝ) : Vec d L))
    simpa [alD, alDD] using h
  unfold alndDer
  exact hW.mul hh

private theorem alnd_aux {W B c X Y : ℝ} (hW : 0 ≤ W) (hWB : W ≤ B) (hc : 0 ≤ c)
    (hX : |X| ≤ 1) (hY : |Y| ≤ c) : |W * X + W * Y| ≤ (c + 1) * B := by
  have h1 : W * |X| ≤ W := mul_le_of_le_one_right hW hX
  have h2 : W * |Y| ≤ W * c := mul_le_mul_of_nonneg_left hY hW
  have h3 : |W * X + W * Y| ≤ |W * X| + |W * Y| := abs_add_le _ _
  have h4 : W * c ≤ B * c := mul_le_mul_of_nonneg_right hWB hc
  rw [abs_mul, abs_mul, abs_of_nonneg hW] at h3
  nlinarith

private theorem alnd_X_bound (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (p q : ℝ)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |a * p * q| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_pos ha]
  have hp0 : 0 ≤ |p| := abs_nonneg p
  have hq0 : 0 ≤ |q| := abs_nonneg q
  have hap : a * |p| ≤ 1 := by
    have := mul_le_mul ha1 hp hp0 zero_le_one
    linarith
  have := mul_le_mul hap hq hq0 zero_le_one
  linarith

private theorem alnd_norm_line (x : Vec d L) (j : Torus d L) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    ‖alLine x j t - x‖ ≤ 1 := by
  have hbase : ‖(Pi.single j (1 : ℝ) : Vec d L)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases h : k = j
    · subst h
      simp
    · simp [h]
  have hsub : alLine x j t - x = t • (Pi.single j (1 : ℝ) : Vec d L) := by
    simp [alLine]
  have ht' : |t| < 1 := by
    simpa [Real.dist_eq] using ht
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have h0 : 0 ≤ |t| := abs_nonneg t
  have h1 : |t| * ‖(Pi.single j (1 : ℝ) : Vec d L)‖ ≤ |t| * 1 :=
    mul_le_mul_of_nonneg_left hbase h0
  linarith

private theorem alnd_hasDerivAt (n : ℕ) (a : ℝ) (f : Vec d L → ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hb : alBounds n f) (hdom : alDom a f) (hfin : alFinite a f)
    (i j : Torus d L) (x : Vec d L) :
    HasDerivAt (fun t => alT a f i (alLine x j t)) (alU a f i j x) 0 := by
  obtain ⟨hD1, hD2⟩ := hb
  obtain ⟨B, hBint, hB⟩ := hdom x
  have hfc : Continuous f := hf.continuous
  have hD1f : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  have hDc : Continuous (fderiv ℝ f) := hD1f.continuous
  have hDDc : Continuous (fderiv ℝ (fderiv ℝ f)) := hD1f.continuous_fderiv one_ne_zero
  have hs : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ one_pos
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y : Vec d L => alW a f (alLine x j t) y *
        alD f i (alStep (alLine x j t) y)) (iid (Torus d L)).toMeasure :=
    Filter.Eventually.of_forall fun t =>
      ((alnd_cont_W a f hfc _).mul (alnd_cont_D f hDc i _)).aestronglyMeasurable
  have hF_int : Integrable (fun y : Vec d L => alW a f (alLine x j 0) y *
      alD f i (alStep (alLine x j 0) y)) (iid (Torus d L)).toMeasure := by
    refine Integrable.mono' (hfin (alLine x j 0)).1
      ((alnd_cont_W a f hfc _).mul (alnd_cont_D f hDc i _)).aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    have h0 : 0 ≤ alW a f (alLine x j 0) y := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    have h1 : |alD f i (alStep (alLine x j 0) y)| ≤ 1 := hD1 i _
    calc alW a f (alLine x j 0) y * |alD f i (alStep (alLine x j 0) y)|
        ≤ alW a f (alLine x j 0) y * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = alW a f (alLine x j 0) y := mul_one _
  have hF'_meas : AEStronglyMeasurable (alndDer a f i j x 0) (iid (Torus d L)).toMeasure :=
    (alnd_cont_der a f hfc hDc hDDc i j x 0).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(iid (Torus d L)).toMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖alndDer a f i j x t y‖ ≤ (2 * ((n : ℝ) + 1) + 1) * B y := by
    refine ae_of_all _ fun y t ht => ?_
    have hW0 : 0 ≤ alW a f (alLine x j t) y := Real.exp_nonneg _
    have hWB : alW a f (alLine x j t) y ≤ B y := hB _ (alnd_norm_line x j t ht) y
    have hc : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
    have hX : |a * alD f j (alStep (alLine x j t) y) * alD f i (alStep (alLine x j t) y)| ≤ 1 :=
      alnd_X_bound a ha ha1 _ _ (hD1 j _) (hD1 i _)
    have hY : |alDD f i j (alStep (alLine x j t) y)| ≤ 2 * ((n : ℝ) + 1) := hD2 i j _
    have e : alndDer a f i j x t y =
        alW a f (alLine x j t) y * (a * alD f j (alStep (alLine x j t) y) *
          alD f i (alStep (alLine x j t) y)) +
        alW a f (alLine x j t) y * alDD f i j (alStep (alLine x j t) y) := by
      unfold alndDer
      ring
    rw [e, Real.norm_eq_abs]
    exact alnd_aux hW0 hWB hc hX hY
  have h_diff : ∀ᵐ y ∂(iid (Torus d L)).toMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s => alW a f (alLine x j s) y * alD f i (alStep (alLine x j s) y))
        (alndDer a f i j x t y) t :=
    ae_of_all _ fun y t _ => alnd_pt a f hf i j x y t
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (iid (Torus d L)).toMeasure)
    (F := fun t y => alW a f (alLine x j t) y * alD f i (alStep (alLine x j t) y))
    (F' := fun t y => alndDer a f i j x t y) (x₀ := 0) (s := Metric.ball (0 : ℝ) 1)
    (bound := fun y => (2 * ((n : ℝ) + 1) + 1) * B y) hs hF_meas hF_int hF'_meas h_bound
    (hBint.const_mul _) h_diff
  have key : ∫ y, alndDer a f i j x 0 y ∂(iid (Torus d L)).toMeasure = alU a f i j x := by
    unfold alU
    congr 1
    funext y
    unfold alndDer
    rw [alnd_line_zero]
    ring
  rw [← key]
  exact hmain.2

public theorem ALNumDiff : Parisi.ALNumDiffStatement := by
  intro d L n a f ha ha1 hf hb hdom hfin i j x
  exact alnd_hasDerivAt n a f ha ha1 hf hb hdom hfin i j x

end Parisi.AuxLevel.Proofs

end
