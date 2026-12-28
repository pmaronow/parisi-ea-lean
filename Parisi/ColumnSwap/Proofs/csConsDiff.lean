module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private theorem column_entry (J : Chain d L) (b s : Torus d L) (σ : Config d L)
    (x y : Torus d L) :
    column J b s σ x y = matrix J (turn b s y σ) false x y :=
  rfl

private theorem mul_entry (A B : Mat d L) (x y : Torus d L) :
    mul A B x y = ∑ z, A x z * B z y :=
  rfl

private theorem diag_mul_entry (v : Vec d L) (M : Mat d L) (x y : Torus d L) :
    mul (diag v) M x y = v x * M x y := by
  show ∑ z, diag v x z * M z y = v x * M x y
  simp [diag, ite_mul]

private theorem identity_mul_entry (M : Mat d L) (x y : Torus d L) :
    mul (identity d L) M x y = M x y := by
  show ∑ z, identity d L x z * M z y = M x y
  simp [identity, ite_mul]

private theorem piece_nil_entry (C : Form d L) (J : Chain d L) (b s : Torus d L)
    (σ : Config d L) (x y : Torus d L) :
    piece b s σ false ⟨[], C, J⟩ x y =
      (C.value σ x - C.value (turn b s y σ) x) *
        matrix J (turn b s y σ) false x y := by
  show mul (identity d L) (deltaMat C.value b s σ (shifted J b s σ false)) x y =
    (C.value σ x - C.value (turn b s y σ) x) * matrix J (turn b s y σ) false x y
  rw [identity_mul_entry]
  rfl

private theorem conv_entry (s0 : Torus d L) (J : Chain d L) (b s : Torus d L)
    (σ : Config d L) (x y : Torus d L) :
    matrix (.conv s0 :: J) σ false x y - column (.conv s0 :: J) b s σ x y =
      0 + mul (factorValue false σ (.conv s0)) (matrix J σ false - column J b s σ) x y := by
  have h1 : matrix (.conv s0 :: J) σ false x y =
      ∑ z, convolve s0 false x z * matrix J σ false z y := rfl
  have h2 : column (.conv s0 :: J) b s σ x y =
      ∑ z, convolve s0 false x z * matrix J (turn b s y σ) false z y := rfl
  have h3 : mul (factorValue false σ (.conv s0)) (matrix J σ false - column J b s σ) x y =
      ∑ z, convolve s0 false x z *
        (matrix J σ false z y - matrix J (turn b s y σ) false z y) := rfl
  rw [h1, h2, h3, zero_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

private theorem mult_entry (C : Form d L) (J : Chain d L) (b s : Torus d L)
    (σ : Config d L) (x y : Torus d L) :
    matrix (.mult C :: J) σ false x y - column (.mult C :: J) b s σ x y =
      piece b s σ false ⟨[], C, J⟩ x y +
        mul (factorValue false σ (.mult C)) (matrix J σ false - column J b s σ) x y := by
  have h1 : matrix (.mult C :: J) σ false x y = C.value σ x * matrix J σ false x y :=
    diag_mul_entry (C.value σ) (matrix J σ false) x y
  have h2 : column (.mult C :: J) b s σ x y =
      C.value (turn b s y σ) x * matrix J (turn b s y σ) false x y :=
    diag_mul_entry (C.value (turn b s y σ)) (matrix J (turn b s y σ) false) x y
  have h3 : mul (factorValue false σ (.mult C)) (matrix J σ false - column J b s σ) x y =
      C.value σ x * (matrix J σ false x y - column J b s σ x y) :=
    diag_mul_entry (C.value σ) (matrix J σ false - column J b s σ) x y
  rw [h1, h2, h3, piece_nil_entry, column_entry]
  ring

public theorem csConsDiff : Parisi.csConsDiffStatement := by
  unfold Parisi.csConsDiffStatement
  intro d L J b s σ f
  funext x y
  cases f with
  | conv s0 => exact conv_entry s0 J b s σ x y
  | mult C => exact mult_entry C J b s σ x y

end Parisi.ColumnSwap.Proofs
