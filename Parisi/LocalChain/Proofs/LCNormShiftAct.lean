module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

private theorem shiftAct_apply {d : Dim} {L : Side} (A : Parisi.Spatial.Mat d L) (c : ℝ)
    (v : Parisi.Spatial.Vec d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.act (fun x y => A x y + c * Parisi.Spatial.identity d L x y) v x =
      Parisi.Spatial.act A v x + c * v x := by
  have h1 : ∀ y, (A x y + c * Parisi.Spatial.identity d L x y) * v y =
      A x y * v y + c * (if x = y then v y else 0) := by
    intro y
    simp only [Parisi.Spatial.identity]
    split_ifs with h
    · subst h
      ring
    · ring
  simp only [Parisi.Spatial.act]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

public theorem LCNormShiftAct : Parisi.LCNormShiftActStatement := by
  intro d L A c v
  funext x
  exact shiftAct_apply A c v x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormShiftAct : Parisi.LCNormShiftActStatement :=
  Parisi.LocalChain.Proofs.LCNormShiftAct
