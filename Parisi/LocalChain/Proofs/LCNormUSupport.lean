module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem conv_true_apply {d : Dim} {L : Side} (s x y : Torus d L) :
    convolve s true x y = torusK d L x y + torusK d L 0 s * identity d L x y :=
  rfl

private theorem torusDist_self_zero {d : Dim} {L : Side} (x : Torus d L) :
    torusDist x x = 0 := by
  unfold torusDist
  simp

private theorem identity_self_one {d : Dim} {L : Side} (x : Torus d L) :
    identity d L x x = 1 := by
  simp [identity]

private theorem identity_of_ne {d : Dim} {L : Side} {x y : Torus d L} (h : x ≠ y) :
    identity d L x y = 0 := by
  simp [identity, h]

private theorem torusK_of_dist_one {d : Dim} {L : Side} {x y : Torus d L}
    (h : torusDist x y = 1) :
    torusK d L x y = (2 * (d.val : ℝ))⁻¹ := by
  simp [torusK, h]

private theorem torusK_of_dist_ne_one {d : Dim} {L : Side} {x y : Torus d L}
    (h : torusDist x y ≠ 1) :
    torusK d L x y = 0 := by
  simp [torusK, h]

public theorem LCNormUSupport : Parisi.LCNormUSupportStatement := by
  unfold Parisi.LCNormUSupportStatement
  intro d L s hdiag h0 h1 x y
  have hq : (0:ℝ) ≤ 1 / (2 * (d.val : ℝ)) := le_trans h0 h1
  rw [conv_true_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [hdiag x, identity_self_one, zero_add, mul_one]
    refine ⟨?_, fun _ => ?_⟩
    · rw [abs_of_nonneg h0]
      exact h1
    · rw [torusDist_self_zero]
      norm_num
  · rw [identity_of_ne hxy, mul_zero, add_zero]
    by_cases hdist : torusDist x y = 1
    · rw [torusK_of_dist_one hdist, one_div]
      refine ⟨?_, fun _ => hdist.le⟩
      exact le_of_eq (abs_of_nonneg (show (0:ℝ) ≤ (2 * (d.val : ℝ))⁻¹ by positivity))
    · rw [torusK_of_dist_ne_one hdist, abs_zero]
      refine ⟨hq, fun h => absurd rfl h⟩

public theorem _root_.Parisi.LCNormUSupport : Parisi.LCNormUSupportStatement :=
  Parisi.LocalChain.Proofs.LCNormUSupport

end Parisi.LocalChain.Proofs
