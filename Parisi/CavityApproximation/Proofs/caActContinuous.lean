module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open Parisi

private theorem caAct_continuous_in_z {m n : ℕ} (B : Fin n → CaVec m) :
    Continuous (caAct B) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private theorem caAct_continuous_in_B {n : ℕ} (z : CaVec n) :
    Continuous (fun D : Fin n → CaVec n => caAct D z) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ =>
    Continuous.mul ((continuous_apply j).comp (continuous_apply i)) continuous_const

public theorem caActContinuous : Parisi.caActContinuousStatement := by
  unfold Parisi.caActContinuousStatement
  intro n B
  exact ⟨caAct_continuous_in_z B, fun z => caAct_continuous_in_B z⟩

end Parisi.CavityApproximation.Proofs
