module
public import Parisi.WeakLaws.Statements.Blocks

namespace Parisi.WeakLaws.Proofs

open Parisi

private def restrictBlocks {C : ℝ} {k m n : ℕ} (h : m ≤ n) :
    C(Fin k → Block C n, Fin k → Block C m) where
  toFun B i a b := B i (Fin.castLE h a) (Fin.castLE h b)
  continuous_toFun := by
    refine continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => ?_
    exact (continuous_apply (Fin.castLE h b)).comp
      ((continuous_apply (Fin.castLE h a)).comp (continuous_apply i))

public theorem wlBlockLift : Parisi.wlBlockLiftStatement := by
  intro C k m n h F
  refine ⟨F.comp (restrictBlocks (C := C) (k := k) h), ?_⟩
  intro R
  rw [ContinuousMap.comp_apply]
  exact congrArg F (funext fun i => funext fun a => funext fun b => rfl)

end Parisi.WeakLaws.Proofs
