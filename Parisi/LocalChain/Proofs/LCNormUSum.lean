module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma identity_nonneg_LC {d : Dim} {L : Side} (x y : Torus d L) :
    0 ≤ identity d L x y := by
  unfold identity
  split_ifs <;> norm_num

private lemma identity_sum_LC {d : Dim} {L : Side} (x : Torus d L) :
    ∑ y, identity d L x y = 1 := by
  unfold identity
  simp

private lemma convolve_true_LC {d : Dim} {L : Side} (s x y : Torus d L) :
    convolve s true x y = torusK d L x y + torusK d L 0 s * identity d L x y := rfl

public theorem LCNormUSum : Parisi.LCNormUSumStatement := by
  intro d L s hnn hsum h0 h1 x
  calc ∑ y, |convolve s true x y|
      = ∑ y, (torusK d L x y + torusK d L 0 s * identity d L x y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [convolve_true_LC]
        exact abs_of_nonneg
          (add_nonneg (hnn x y) (mul_nonneg h0 (identity_nonneg_LC x y)))
    _ = (∑ y, torusK d L x y) + torusK d L 0 s * ∑ y, identity d L x y := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 1 + torusK d L 0 s := by
        rw [hsum x, identity_sum_LC x, mul_one]
    _ ≤ 2 := by linarith

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormUSum : Parisi.LCNormUSumStatement :=
  Parisi.LocalChain.Proofs.LCNormUSum
