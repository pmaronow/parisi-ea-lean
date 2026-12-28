module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private lemma mul_low_apply_eq {d : Dim} {L : Side} (K : Mat d L) (x y : Torus d L) :
    mul K (low d L) x y = K x y - mul K (high d L) x y := by
  simp [mul, low, identity, mul_sub, Finset.sum_sub_distrib, mul_ite]

public theorem LCNormRemoved : Parisi.LCNormRemovedStatement := by
  intro d L s h
  funext x y
  have hPK : mul (high d L) (torusK d L) x y = mul (torusK d L) (high d L) x y := by
    rw [h]
  have e1 : convolve s true x y = torusK d L x y + torusK d L 0 s * identity d L x y := rfl
  have e2 : convolve s false x y =
      mul (torusK d L) (low d L) x y + torusK d L 0 s * identity d L x y := rfl
  rw [Pi.sub_apply, Pi.sub_apply, e1, e2, mul_low_apply_eq, hPK]
  ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormRemoved : Parisi.LCNormRemovedStatement :=
  Parisi.LocalChain.Proofs.LCNormRemoved
