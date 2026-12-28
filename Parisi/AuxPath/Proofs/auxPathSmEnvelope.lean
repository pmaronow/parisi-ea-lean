module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Metric Set

private lemma norm_le_sum_abs_aux {I : Type} [Fintype I] (y : I → ℝ) :
    ‖y‖ ≤ ∑ i, |y i| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i))).2 ?_
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg (y j))
    (Finset.mem_univ i)

private lemma abs_le_abs_zero_add_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (K : ℝ) (hdiff : Differentiable ℝ F) (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K)
    (z : E) : |F z| ≤ |F 0| + K * ‖z‖ := by
  have h1 : ‖F z - F 0‖ ≤ K * ‖z - 0‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) (fun x _ => hK x)
      convex_univ (mem_univ 0) (mem_univ z)
  rw [sub_zero, Real.norm_eq_abs] at h1
  have h2 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [le_abs_self (F 0), neg_abs_le (F 0), h2.1, h2.2]

private lemma norm_add_ball_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u x : E) (hu : u ∈ ball x 1) : ‖u‖ ≤ ‖x‖ + 1 := by
  have hd : ‖u - x‖ < 1 := by
    have := mem_ball.1 hu
    rwa [dist_eq_norm] at this
  have h := norm_add_le (u - x) x
  rw [sub_add_cancel] at h
  linarith

public theorem auxPathSmEnvelope : Parisi.auxPathSmEnvelopeStatement := by
  intro hg E _ _ I _ T F m hF
  obtain ⟨hsm, hbd⟩ := hF
  obtain ⟨K, hK0, hK⟩ := hbd 1 le_rfl
  have hdiff : Differentiable ℝ F := hsm.differentiable (by simp)
  have hfd : ∀ x, ‖fderiv ℝ F x‖ ≤ K := by
    intro x
    have h1 := hK x
    rw [norm_iteratedFDeriv_one] at h1
    exact h1
  unfold Parisi.auxPathSmLocal
  intro x
  set D : ℝ := |F 0| + K * (‖x‖ + 1 + ‖T‖) with hD_def
  have hD0 : 0 ≤ D := by
    have : 0 ≤ K * (‖x‖ + 1 + ‖T‖) := mul_nonneg hK0 (by positivity)
    have := abs_nonneg (F 0)
    rw [hD_def]
    linarith
  refine ⟨Parisi.Local.envelope (I := I) (|m| * D), hg.2.1 I (|m| * D), ?_⟩
  intro u hu y
  have hS0 : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg (y i)
  have hn : ‖y‖ ≤ ∑ i, |y i| := norm_le_sum_abs_aux y
  have hu' : ‖u‖ ≤ ‖x‖ + 1 := norm_add_ball_aux u x hu
  have hTy : ‖T y‖ ≤ ‖T‖ * ‖y‖ := ContinuousLinearMap.le_opNorm T y
  have hnorm : ‖u + T y‖ ≤ ‖x‖ + 1 + ‖T‖ * ‖y‖ := by
    have := norm_add_le u (T y)
    linarith
  have hKt0 : 0 ≤ K * ‖T‖ := mul_nonneg hK0 (norm_nonneg T)
  have hKt : K * ‖T‖ ≤ D := by
    have : 0 ≤ K * (‖x‖ + 1) := mul_nonneg hK0 (by positivity)
    have := abs_nonneg (F 0)
    rw [hD_def]
    nlinarith
  have h2 : K * ‖u + T y‖ ≤ K * (‖x‖ + 1 + ‖T‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left hnorm hK0
  have hF1 := abs_le_abs_zero_add_aux F K hdiff hfd (u + T y)
  have h4 : K * ‖T‖ * ‖y‖ ≤ D * ∑ i, |y i| := by
    have a1 : K * ‖T‖ * ‖y‖ ≤ K * ‖T‖ * ∑ i, |y i| :=
      mul_le_mul_of_nonneg_left hn hKt0
    have a2 : K * ‖T‖ * ∑ i, |y i| ≤ D * ∑ i, |y i| :=
      mul_le_mul_of_nonneg_right hKt hS0
    linarith
  have hFbound : |F (u + T y)| ≤ D * (1 + ∑ i, |y i|) := by
    have hKX : 0 ≤ K * (‖x‖ + 1) := mul_nonneg hK0 (by positivity)
    have hab : 0 ≤ |F 0| := abs_nonneg (F 0)
    rw [hD_def] at h4 ⊢
    nlinarith
  have hA : 0 ≤ |m| := abs_nonneg m
  unfold Parisi.Local.envelope
  show Real.exp (m * F (u + T y)) ≤ _
  apply Real.exp_le_exp.mpr
  calc m * F (u + T y) ≤ |m * F (u + T y)| := le_abs_self _
    _ = |m| * |F (u + T y)| := abs_mul _ _
    _ ≤ |m| * (D * (1 + ∑ i, |y i|)) := mul_le_mul_of_nonneg_left hFbound hA
    _ = |m| * D * (1 + ∑ i, |y i|) := by ring

end Parisi.AuxPath.Proofs
