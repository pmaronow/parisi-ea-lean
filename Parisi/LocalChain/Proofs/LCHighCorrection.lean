module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma lcHighRow_sub_edge {d : Dim} {L : Side} (s : Torus d L) (σ : Config d L) :
    lcHighRow s σ - lcHighEdge 0 s σ =
      torusK d L 0 s * (u σ 0 1 0 - u σ 0 1 s) := by
  unfold lcHighRow lcHighEdge Parisi.Spatial.row Parisi.Spatial.raw
    Parisi.Spatial.phiDiff Parisi.Spatial.diff
  simp only [zero_add]
  ring

private lemma torusK_nonneg {d : Dim} {L : Side} (x y : Torus d L) :
    0 ≤ torusK d L x y := by
  unfold torusK
  split_ifs <;> positivity

private lemma torusK_mul_two_le {d : Dim} {L : Side} (x y : Torus d L) :
    torusK d L x y * 2 ≤ 1 / (d.val : ℝ) := by
  unfold torusK
  split_ifs with h
  · have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.property
    have hd' : (d.val : ℝ) ≠ 0 := ne_of_gt hd
    have heq : (2 * (d.val : ℝ))⁻¹ * 2 = 1 / (d.val : ℝ) := by
      field_simp
    exact le_of_eq heq
  · simp only [zero_mul]
    positivity

public theorem LCHighCorrection : Parisi.LCHighCorrectionStatement := by
  unfold Parisi.LCHighCorrectionStatement
  intro d L s σ h
  rw [lcHighRow_sub_edge, abs_mul, abs_of_nonneg (torusK_nonneg 0 s)]
  calc torusK d L 0 s * |u σ 0 1 0 - u σ 0 1 s|
      ≤ torusK d L 0 s * 2 :=
        mul_le_mul_of_nonneg_left h (torusK_nonneg 0 s)
    _ ≤ 1 / (d.val : ℝ) := torusK_mul_two_le 0 s

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighCorrection : Parisi.LCHighCorrectionStatement :=
  Parisi.LocalChain.Proofs.LCHighCorrection
