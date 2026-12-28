module

public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

private theorem lcOddTranslate_injective {d : Parisi.Dim} {L : Parisi.Side} (y : Parisi.Torus d L) :
    Function.Injective (fun x : Parisi.Torus d L => y + x) :=
  fun _ _ h => add_left_cancel h

public theorem LCOddMove : Parisi.LCOddMoveStatement := by
  unfold Parisi.LCOddMoveStatement
  intro d L r b y σ
  refine ⟨?_, ?_⟩
  ·
    funext i z
    show σ i (y + y + r - (y + z)) = σ i (y + (r - z))
    congr 1
    abel
  ·
    have hS : y + b + Parisi.LCOddS r b = y + Parisi.LCOddD r b := by
      unfold Parisi.LCOddS
      abel
    funext i z
    show σ i (Equiv.swap (y + b) (y + b + Parisi.LCOddS r b) (y + z)) =
      σ i (y + Equiv.swap b (Parisi.LCOddD r b) z)
    rw [hS]
    exact congrArg (σ i) ((lcOddTranslate_injective y).swap_apply b (Parisi.LCOddD r b) z)

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddMove : Parisi.LCOddMoveStatement :=
  Parisi.LocalChain.Proofs.LCOddMove
