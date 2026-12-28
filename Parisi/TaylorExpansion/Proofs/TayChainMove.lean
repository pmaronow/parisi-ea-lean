module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem move_move_shift (σ : Config d L) (x y : Torus d L) :
    move (move σ x) y = move σ (x + y) := by
  funext i z
  simp only [move, add_assoc]

private theorem form_value_move (C : Form d L) (σ : Config d L) (x y : Torus d L) :
    C.value (move σ x) y = C.value σ (x + y) := by
  simp only [Form.value, move_move_shift]

private theorem diag_move (C : Form d L) (σ : Config d L) (x y z : Torus d L) :
    diag (C.value (move σ x)) y z = diag (C.value σ) (x + y) (x + z) := by
  simp only [diag, form_value_move, add_right_inj]

private theorem conv_shift (hG : Parisi.tayGConv d L) (s : Torus d L)
    (x y z : Torus d L) :
    convolve s false (x + y) (x + z) = convolve s false y z := by
  have h := hG s y z x
  rw [add_comm x y, add_comm x z]
  exact h

private theorem factor_move (hG : Parisi.tayGConv d L) (f : Factor d L)
    (σ : Config d L) (x y z : Torus d L) :
    factorValue false (move σ x) f y z = factorValue false σ f (x + y) (x + z) := by
  cases f with
  | conv s =>
    show convolve s false y z = convolve s false (x + y) (x + z)
    exact (conv_shift hG s x y z).symm
  | mult C =>
    show diag (C.value (move σ x)) y z = diag (C.value σ) (x + y) (x + z)
    exact diag_move C σ x y z

private theorem chain_move (hG : Parisi.tayGConv d L) (J : Chain d L) :
    ∀ (σ : Config d L) (x y z : Torus d L),
      matrix J (move σ x) false y z = matrix J σ false (x + y) (x + z) := by
  induction J with
  | nil =>
    intro σ x y z
    show identity d L y z = identity d L (x + y) (x + z)
    simp [identity]
  | cons f J ih =>
    intro σ x y z
    show ∑ w, factorValue false (move σ x) f y w * matrix J (move σ x) false w z
      = ∑ w, factorValue false σ f (x + y) w * matrix J σ false w (x + z)
    calc ∑ w, factorValue false (move σ x) f y w * matrix J (move σ x) false w z
        = ∑ w, factorValue false σ f (x + y) (x + w) * matrix J σ false (x + w) (x + z) := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [factor_move hG, ih]
      _ = ∑ w, factorValue false σ f (x + y) w * matrix J σ false w (x + z) :=
          Equiv.sum_comp (Equiv.addLeft x)
            (fun v => factorValue false σ f (x + y) v * matrix J σ false v (x + z))

public theorem TayChainMove : Parisi.TayChainMoveStatement := by
  intro d L hG J σ x y z
  exact chain_move hG J σ x y z

end Parisi.TaylorExpansion.Proofs
