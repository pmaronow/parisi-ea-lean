module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private lemma telescope_identity {d : Dim} {L : Side} (T U A B : Mat d L)
    (x y : Torus d L) :
    mul T A x y - mul U B x y = -(mul (U - T) A x y) + mul U (A - B) x y := by
  unfold mul
  simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

public theorem LCNormTelescope : Parisi.LCNormTelescopeStatement := by
  unfold Parisi.LCNormTelescopeStatement
  intro d L T U A B x y
  rw [telescope_identity T U A B x y]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_neg]

end Parisi.LocalChain.Proofs
