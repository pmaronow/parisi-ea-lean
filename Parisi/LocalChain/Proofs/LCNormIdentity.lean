module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcNorm_identity_act {d : Dim} {L : Side} (v : Vec d L) (x : Torus d L) :
    act (identity d L) v x = v x := by
  simp [act, identity, ite_mul]

private theorem lcNorm_identity_row_sizeSq {d : Dim} {L : Side} (x : Torus d L) :
    sizeSq (identity d L x) = 1 := by
  have hsq : ∀ y : Torus d L, ((if x = y then (1:ℝ) else 0)) ^ 2 = if x = y then 1 else 0 := by
    intro y
    split_ifs <;> norm_num
  simp [sizeSq, identity, hsq]

public theorem LCNormIdentity : Parisi.LCNormIdentityStatement := by
  unfold Parisi.LCNormIdentityStatement
  intro d L
  unfold OpBound RowBound
  refine ⟨⟨zero_le_one, fun v => ?_⟩, ⟨zero_le_one, fun x => ?_⟩⟩
  · have hact : act (identity d L) v = v := funext (lcNorm_identity_act v)
    rw [hact]
    simp
  · rw [lcNorm_identity_row_sizeSq x]
    norm_num

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormIdentity : Parisi.LCNormIdentityStatement :=
  Parisi.LocalChain.Proofs.LCNormIdentity
