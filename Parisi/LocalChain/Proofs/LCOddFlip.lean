module

public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi Spatial

private theorem pull_pull_D {d : Dim} {L : Side} (P R : Torus d L → Torus d L)
    (τ : Config d L) :
    LCOddPull P (LCOddPull R τ) = LCOddPull (R ∘ P) τ :=
  rfl

private theorem comp_D_D {d : Dim} {L : Side} (r : Torus d L)
    (P : Torus d L → Torus d L) :
    LCOddD r ∘ (LCOddD r ∘ P) = P := by
  funext z
  exact sub_sub_cancel r (P z)

public theorem LCOddFlip : Parisi.LCOddFlipStatement := by
  unfold Parisi.LCOddFlipStatement
  intro d L a r P Q τ
  simp only [LCOddValue, pull_pull_D, comp_D_D]
  ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddFlip : Parisi.LCOddFlipStatement := Parisi.LocalChain.Proofs.LCOddFlip
