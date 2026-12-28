module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma mul_assoc_mat (A B C : Mat d L) : mul (mul A B) C = mul A (mul B C) := by
  funext x y
  simp only [mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma mul_add_mat (A B C : Mat d L) : mul A (B + C) = mul A B + mul A C := by
  funext x y
  simp only [mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma mul_zero_mat (A : Mat d L) : mul A 0 = 0 := by
  funext x y
  simp [mul]

private lemma matrix_cons (f : Factor d L) (J : Chain d L) (σ : Config d L) :
    matrix (f :: J) σ = mul (factorValue false σ f) (matrix J σ) :=
  rfl

private lemma piece_push (f : Factor d L) (b s : Torus d L) (σ : Config d L) (c : Cut d L) :
    piece b s σ false (Cut.push f c) = mul (factorValue false σ f) (piece b s σ false c) := by
  show mul (matrix (f :: c.left) σ) (deltaMat c.mid.value b s σ (shifted c.right b s σ false)) =
    mul (factorValue false σ f) (mul (matrix c.left σ) (deltaMat c.mid.value b s σ (shifted c.right b s σ false)))
  rw [matrix_cons, mul_assoc_mat]

public theorem csPushPieces : Parisi.csPushPiecesStatement := by
  intro d L f l b s σ
  induction l with
  | nil =>
    simp only [pieces, List.map_nil, List.sum_nil]
    exact (mul_zero_mat _).symm
  | cons c l ih =>
    have h1 : pieces ((c :: l).map (Cut.push f)) b s σ false =
        piece b s σ false (Cut.push f c) + pieces (l.map (Cut.push f)) b s σ false := by
      simp only [pieces, List.map_cons, List.sum_cons]
    have h2 : pieces (c :: l) b s σ false = piece b s σ false c + pieces l b s σ false := by
      simp only [pieces, List.map_cons, List.sum_cons]
    rw [h1, ih, piece_push, h2, mul_add_mat]

end Parisi.ColumnSwap.Proofs
