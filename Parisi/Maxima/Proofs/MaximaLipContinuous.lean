module
public import Parisi.Maxima.Statements.Transport

namespace Parisi.Maxima.Proofs

open Filter Topology

private theorem sqNorm_sub_continuous {I : Type} [Fintype I] (y : I → ℝ) :
    Continuous fun x : I → ℝ => Parisi.Local.sqNorm (x - y) := by
  unfold Parisi.Local.sqNorm
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2

private theorem bound_tendsto {I : Type} [Fintype I] (L : ℝ) (y : I → ℝ) :
    Tendsto (fun x : I → ℝ => L ^ 2 * Parisi.Local.sqNorm (x - y)) (𝓝 y) (𝓝 0) := by
  have hc : Continuous fun x : I → ℝ => L ^ 2 * Parisi.Local.sqNorm (x - y) :=
    continuous_const.mul (sqNorm_sub_continuous y)
  have h0 : L ^ 2 * Parisi.Local.sqNorm (y - y) = 0 := by
    simp [Parisi.Local.sqNorm]
  have := hc.tendsto y
  rw [h0] at this
  exact this

private theorem continuousAt_of_lip {I : Type} [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ)
    (hf : Parisi.Local.lip L f) (y : I → ℝ) : ContinuousAt f y := by
  have hsq : Tendsto (fun x : I → ℝ => (f x - f y) ^ 2) (𝓝 y) (𝓝 0) :=
    squeeze_zero (fun x => sq_nonneg _) (fun x => hf x y) (bound_tendsto L y)
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  have habs : Tendsto (fun x : I → ℝ => |f x - f y|) (𝓝 y) (𝓝 0) := by
    refine hsqrt.congr fun x => ?_
    exact Real.sqrt_sq_eq_abs _
  have hdist : Tendsto (fun x : I → ℝ => dist (f x) (f y)) (𝓝 y) (𝓝 0) := by
    refine habs.congr fun x => ?_
    rw [Real.dist_eq]
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

public theorem MaximaLipContinuous : Parisi.MaximaLipContinuousStatement := by
  intro I _ L f hf
  rw [continuous_iff_continuousAt]
  intro y
  exact continuousAt_of_lip L f hf y

end Parisi.Maxima.Proofs
