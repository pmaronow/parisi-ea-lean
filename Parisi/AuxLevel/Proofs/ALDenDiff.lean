module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open MeasureTheory Filter Topology
open scoped ContDiff

variable {d : Dim} {L : Side}

private theorem continuous_alStep_right (z : Parisi.Spatial.Vec d L) :
    Continuous (fun y : Parisi.Spatial.Vec d L => alStep z y) := by
  apply continuous_pi
  intro j
  unfold alStep
  exact continuous_const.add (continuous_const.mul (continuous_apply j))

private theorem continuous_alW (a : ℝ) (f : Parisi.Spatial.Vec d L → ℝ)
    (hf : Continuous f) (z : Parisi.Spatial.Vec d L) :
    Continuous (fun y : Parisi.Spatial.Vec d L => alW a f z y) := by
  unfold alW
  exact Real.continuous_exp.comp (continuous_const.mul (hf.comp (continuous_alStep_right z)))

private theorem continuous_alDeriv (f : Parisi.Spatial.Vec d L → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Torus d L) (z : Parisi.Spatial.Vec d L) :
    Continuous (fun y : Parisi.Spatial.Vec d L => alD f i (alStep z y)) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  unfold alD
  exact (hfd.comp (continuous_alStep_right z)).clm_apply continuous_const

private theorem norm_alLine_sub_le (x : Parisi.Spatial.Vec d L) (i : Torus d L) (t : ℝ)
    (ht : |t| ≤ 1) : ‖alLine x i t - x‖ ≤ 1 := by
  have h : alLine x i t - x = t • (Pi.single i (1 : ℝ) : Torus d L → ℝ) := by
    simp [alLine]
  rw [h, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
  exact ht

private theorem hasDerivAt_alW (a : ℝ) (f : Parisi.Spatial.Vec d L → ℝ) (hf : ContDiff ℝ ∞ f)
    (x y : Parisi.Spatial.Vec d L) (i : Torus d L) (t : ℝ) :
    HasDerivAt (fun s => alW a f (alLine x i s) y)
      (alW a f (alLine x i t) y * (a * alD f i (alStep (alLine x i t) y))) t := by
  have hline : (fun s : ℝ => alStep (alLine x i s) y) =
      fun s : ℝ => alStep x y + s • (Pi.single i (1 : ℝ) : Torus d L → ℝ) := by
    funext s j
    simp only [alStep, alLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : HasDerivAt (fun s : ℝ => s • (Pi.single i (1 : ℝ) : Torus d L → ℝ))
      (Pi.single i (1 : ℝ) : Torus d L → ℝ) t := by
    have := (hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ) : Torus d L → ℝ)
    rwa [one_smul] at this
  have hp : HasDerivAt (fun s : ℝ => alStep (alLine x i s) y)
      (Pi.single i (1 : ℝ) : Torus d L → ℝ) t := by
    rw [hline]
    exact h1.const_add (alStep x y)
  have hfd : HasFDerivAt f (fderiv ℝ f (alStep (alLine x i t) y)) (alStep (alLine x i t) y) :=
    ((hf.differentiable (by simp)) _).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => f (alStep (alLine x i s) y))
      (alD f i (alStep (alLine x i t) y)) t :=
    hfd.comp_hasDerivAt t hp
  have hE := (hc.const_mul a).exp
  unfold alW
  exact hE

public theorem ALDenDiff : Parisi.ALDenDiffStatement := by
  unfold Parisi.ALDenDiffStatement
  intro d L n a f ha ha1 hf hB hdom hfin
  unfold Parisi.alBounds at hB
  obtain ⟨hD, -⟩ := hB
  unfold Parisi.alDom at hdom
  unfold Parisi.alFinite at hfin
  unfold Parisi.alZD
  intro i x
  obtain ⟨B, hBint, hBle⟩ := hdom x
  have hcont : Continuous f := hf.continuous
  have h0 : alLine x i 0 = x := by simp [alLine]
  have key : HasDerivAt (fun t : ℝ => ∫ y, alW a f (alLine x i t) y ∂(iid (Torus d L)).toMeasure)
      (∫ y, alW a f (alLine x i 0) y * (a * alD f i (alStep (alLine x i 0) y))
        ∂(iid (Torus d L)).toMeasure) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t y => alW a f (alLine x i t) y)
      (F' := fun t y => alW a f (alLine x i t) y * (a * alD f i (alStep (alLine x i t) y)))
      (x₀ := 0) (s := Metric.ball (0 : ℝ) 1) (bound := B)
      (Metric.ball_mem_nhds 0 one_pos) ?_ ?_ ?_ ?_ hBint ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        (continuous_alW a f hcont (alLine x i t)).aestronglyMeasurable
    · have hint : Integrable (fun y => alW a f (alLine x i 0) y) (iid (Torus d L)).toMeasure := by
        rw [h0]
        exact (hfin x).1
      exact hint
    · exact ((continuous_alW a f hcont (alLine x i 0)).mul
        (continuous_const.mul (continuous_alDeriv f hf i (alLine x i 0)))).aestronglyMeasurable
    · refine MeasureTheory.ae_of_all _ (fun y t ht => ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hu : ‖alLine x i t - x‖ ≤ 1 := norm_alLine_sub_le x i t ht.le
      have hW : alW a f (alLine x i t) y ≤ B y := hBle (alLine x i t) hu y
      have hWnn : 0 ≤ alW a f (alLine x i t) y := by
        unfold alW
        exact (Real.exp_pos _).le
      have hDb : |a * alD f i (alStep (alLine x i t) y)| ≤ 1 := by
        rw [abs_mul, abs_of_pos ha]
        exact (mul_le_mul ha1 (hD i _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc ‖alW a f (alLine x i t) y * (a * alD f i (alStep (alLine x i t) y))‖
          = alW a f (alLine x i t) y * |a * alD f i (alStep (alLine x i t) y)| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hWnn]
        _ ≤ alW a f (alLine x i t) y * 1 := mul_le_mul_of_nonneg_left hDb hWnn
        _ = alW a f (alLine x i t) y := mul_one _
        _ ≤ B y := hW
    · exact MeasureTheory.ae_of_all _ (fun y t _ => hasDerivAt_alW a f hf x y i t)
  rw [h0] at key
  have hT : a * alT a f i x =
      ∫ y, alW a f x y * (a * alD f i (alStep x y)) ∂(iid (Torus d L)).toMeasure := by
    unfold alT
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  rw [hT]
  exact key

end Parisi.AuxLevel.Proofs
