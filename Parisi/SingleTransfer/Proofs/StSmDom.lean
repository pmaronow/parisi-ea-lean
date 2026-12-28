module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem stSm_abs_sum_nonneg {I : Type} [Fintype I] (y : I → ℝ) :
    0 ≤ ∑ i, |y i| :=
  Finset.sum_nonneg fun i _ => abs_nonneg (y i)

private theorem stSm_norm_le_of_mem_ball {I : Type} [Fintype I] {x u : I → ℝ}
    (hu : u ∈ Metric.ball x 1) : ‖u‖ ≤ ‖x‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have h := norm_sub_norm_le u x
  linarith

private theorem stSm_kernel_abs_le {I : Type} [Fintype I]
    (hD : Parisi.ST.Sm.DualFacts I)
    {g : (I → ℝ) → ℝ} {A : ℝ}
    (hg : ∀ y, |g y| ≤ Parisi.Local.envelope A y)
    {R C : ℝ} (hR : 0 ≤ R) (hC : A + R + 1 ≤ C) {u y : I → ℝ} (hu : ‖u‖ ≤ R) :
    |Parisi.ST.Sm.kernel g u y| ≤ Real.exp (C * (1 + ∑ i, |y i|)) := by
  have hS := stSm_abs_sum_nonneg y
  have hl : Parisi.Local.lin u y ≤ R * ∑ i, |y i| :=
    (le_abs_self _).trans ((hD.2.2.2 u y).trans (mul_le_mul_of_nonneg_right hu hS))
  have h1 : Real.exp (Parisi.Local.lin u y) ≤ Real.exp (R * ∑ i, |y i|) :=
    Real.exp_le_exp.mpr hl
  have h4 : |g y| ≤ Real.exp (A * (1 + ∑ i, |y i|)) := hg y
  have h2 : |Parisi.ST.Sm.kernel g u y| =
      Real.exp (Parisi.Local.lin u y) * |g y| := by
    unfold Parisi.ST.Sm.kernel
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h6 : (A + R + 1) * (1 + ∑ i, |y i|) ≤ C * (1 + ∑ i, |y i|) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have h5 : R * ∑ i, |y i| + A * (1 + ∑ i, |y i|) ≤
      (A + R + 1) * (1 + ∑ i, |y i|) := by
    nlinarith
  rw [h2]
  calc Real.exp (Parisi.Local.lin u y) * |g y|
      ≤ Real.exp (R * ∑ i, |y i|) * Real.exp (A * (1 + ∑ i, |y i|)) :=
        mul_le_mul h1 h4 (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (R * ∑ i, |y i| + A * (1 + ∑ i, |y i|)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + ∑ i, |y i|)) := Real.exp_le_exp.mpr (h5.trans h6)

private theorem stSm_diffKernel_norm_le {I : Type} [Fintype I]
    (hD : Parisi.ST.Sm.DualFacts I)
    {g : (I → ℝ) → ℝ} {A : ℝ}
    (hg : ∀ y, |g y| ≤ Parisi.Local.envelope A y)
    {R C : ℝ} (hR : 0 ≤ R) (hC : A + R + 2 ≤ C) {u y : I → ℝ} (hu : ‖u‖ ≤ R) :
    ‖Parisi.ST.Sm.diffKernel g u y‖ ≤ Real.exp (C * (1 + ∑ i, |y i|)) := by
  have hS := stSm_abs_sum_nonneg y
  have hk : |Parisi.ST.Sm.kernel g u y| ≤ Real.exp ((A + R + 1) * (1 + ∑ i, |y i|)) :=
    stSm_kernel_abs_le hD hg hR (le_refl (A + R + 1)) hu
  have hdual : ‖Parisi.ST.Sm.dual y‖ ≤ ∑ i, |y i| := hD.2.2.1 y
  have hpos := Real.exp_pos ((A + R + 1) * (1 + ∑ i, |y i|))
  have hS1 : ∑ i, |y i| ≤ Real.exp (∑ i, |y i|) := by
    linarith [Real.add_one_le_exp (∑ i, |y i|)]
  have h7 : (A + R + 2) * (1 + ∑ i, |y i|) ≤ C * (1 + ∑ i, |y i|) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have h6 : (A + R + 1) * (1 + ∑ i, |y i|) + ∑ i, |y i| ≤ C * (1 + ∑ i, |y i|) := by
    nlinarith
  unfold Parisi.ST.Sm.diffKernel
  rw [norm_smul, Real.norm_eq_abs]
  calc |Parisi.ST.Sm.kernel g u y| * ‖Parisi.ST.Sm.dual y‖
      ≤ Real.exp ((A + R + 1) * (1 + ∑ i, |y i|)) * ∑ i, |y i| :=
        mul_le_mul hk hdual (norm_nonneg _) hpos.le
    _ ≤ Real.exp ((A + R + 1) * (1 + ∑ i, |y i|)) * Real.exp (∑ i, |y i|) :=
        mul_le_mul_of_nonneg_left hS1 hpos.le
    _ = Real.exp ((A + R + 1) * (1 + ∑ i, |y i|) + ∑ i, |y i|) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + ∑ i, |y i|)) := Real.exp_le_exp.mpr h6

public theorem StSmDom : Parisi.StSmDomStatement := by
  unfold Parisi.StSmDomStatement Parisi.ST.Sm.Dominated
  intro hG I _ hD g hg
  have hEnv : ∀ (J : Type) [Fintype J] (C : ℝ),
      Integrable (Parisi.Local.envelope (I := J) C) (Parisi.iid J).toMeasure := by
    unfold Parisi.Contracts.GaussianStatement at hG
    exact hG.2.1
  obtain ⟨_, A, hA, hgA⟩ := hg
  intro x
  refine ⟨fun y => Parisi.Local.envelope (A + (‖x‖ + 1) + 2) y,
    hEnv I (A + (‖x‖ + 1) + 2), ?_, ?_⟩
  · intro y
    exact stSm_kernel_abs_le (R := ‖x‖ + 1) (C := A + (‖x‖ + 1) + 2) (u := x) (y := y)
      hD hgA (by positivity) (by linarith) (by linarith)
  · intro y u hu
    exact stSm_diffKernel_norm_le (R := ‖x‖ + 1) (C := A + (‖x‖ + 1) + 2) hD hgA
      (by positivity) (by linarith) (stSm_norm_le_of_mem_ball hu)

end Parisi.SingleTransfer.Proofs
