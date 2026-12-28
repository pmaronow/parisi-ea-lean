module
public import Parisi.TorusSpectrum.Statements.Symbols

namespace Parisi.TorusSpectrum.Proofs

open Parisi.Spatial

private theorem identity_act_apply {d : Dim} {L : Side} (v : Vec d L) (x : Torus d L) :
    act (identity d L) v x = v x := by
  unfold act identity
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem low_act_apply {d : Dim} {L : Side} (v : Vec d L) (x : Torus d L) :
    act (low d L) v x = v x - act (high d L) v x := by
  unfold low
  have hsplit : act (identity d L - high d L) v x = act (identity d L) v x - act (high d L) v x := by
    unfold act
    simp only [Pi.sub_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hsplit, identity_act_apply]

public theorem TSLowAction : Parisi.TSLowActionStatement := by
  intro d L v
  funext x
  rw [Pi.sub_apply, low_act_apply]

end Parisi.TorusSpectrum.Proofs
