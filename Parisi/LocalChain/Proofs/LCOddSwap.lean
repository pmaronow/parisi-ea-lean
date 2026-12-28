module

public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi
open Spatial

private theorem lcodd_D_involutive {d : Dim} {L : Side} (r : Torus d L) :
    Function.Involutive (LCOddD r) :=
  fun z => sub_sub_cancel r z

private theorem lcodd_D_injective {d : Dim} {L : Side} (r : Torus d L) :
    Function.Injective (LCOddD r) :=
  (lcodd_D_involutive r).injective

private theorem lcodd_B_D {d : Dim} {L : Side} (r b z : Torus d L) :
    LCOddB r b (LCOddD r z) = LCOddD r (LCOddB r b z) := by
  have h := Function.Injective.swap_apply (lcodd_D_injective r) b (LCOddD r b) z
  rw [lcodd_D_involutive r b, Equiv.swap_comm (LCOddD r b) b] at h
  exact h

private theorem lcodd_B_B {d : Dim} {L : Side} (r b z : Torus d L) :
    LCOddB r b (LCOddB r b z) = z :=
  Equiv.swap_apply_self b (LCOddD r b) z

private theorem lcodd_pull_B_P {d : Dim} {L : Side} (r b : Torus d L)
    (P : Torus d L → Torus d L) (τ : Config d L) :
    LCOddPull P (LCOddPull (LCOddB r b) τ) = LCOddPull (LCOddB r b ∘ P) τ :=
  rfl

private theorem lcodd_pull_BP_B {d : Dim} {L : Side} (r b : Torus d L)
    (P : Torus d L → Torus d L) (τ : Config d L) :
    LCOddPull (LCOddB r b ∘ P) (LCOddPull (LCOddB r b) τ) = LCOddPull P τ := by
  funext i z
  show τ i (LCOddB r b (LCOddB r b (P z))) = τ i (P z)
  rw [lcodd_B_B]

private theorem lcodd_pull_DP_B {d : Dim} {L : Side} (r b : Torus d L)
    (P : Torus d L → Torus d L) (τ : Config d L) :
    LCOddPull (LCOddD r ∘ P) (LCOddPull (LCOddB r b) τ) =
      LCOddPull (LCOddD r ∘ (LCOddB r b ∘ P)) τ := by
  funext i z
  show τ i (LCOddB r b (LCOddD r (P z))) = τ i (LCOddD r (LCOddB r b (P z)))
  rw [lcodd_B_D]

private theorem lcodd_pull_DBP_B {d : Dim} {L : Side} (r b : Torus d L)
    (P : Torus d L → Torus d L) (τ : Config d L) :
    LCOddPull (LCOddD r ∘ (LCOddB r b ∘ P)) (LCOddPull (LCOddB r b) τ) =
      LCOddPull (LCOddD r ∘ P) τ := by
  funext i z
  show τ i (LCOddB r b (LCOddD r (LCOddB r b (P z)))) = τ i (LCOddD r (P z))
  rw [lcodd_B_D, lcodd_B_B]

public theorem LCOddSwap : Parisi.LCOddSwapStatement := by
  intro d L a r b P τ
  unfold LCOddValue
  rw [lcodd_pull_B_P r b P τ, lcodd_pull_BP_B r b P τ, lcodd_pull_DP_B r b P τ,
    lcodd_pull_DBP_B r b P τ]
  ring

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddSwap : Parisi.LCOddSwapStatement :=
  Parisi.LocalChain.Proofs.LCOddSwap
