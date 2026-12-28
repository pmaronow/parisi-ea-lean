module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem oiE_mul_assoc (A B C : Mat d L) :
    mul (mul A B) C = mul A (mul B C) := by
  funext x y
  simp only [mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem oiE_mul_identity_left (A : Mat d L) :
    mul (identity d L) A = A := by
  funext x y
  simp [mul, identity, ite_mul]

private theorem oiE_mul_identity_right (A : Mat d L) :
    mul A (identity d L) = A := by
  funext x y
  simp [mul, identity, mul_ite]

private theorem oiE_act_mul (A B : Mat d L) (v : Vec d L) :
    act (mul A B) v = act A (act B v) := by
  funext x
  simp only [act, mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem oiE_act_diag (c v : Vec d L) :
    act (diag c) v = fun x => c x * v x := by
  funext x
  simp [act, diag, ite_mul]

private theorem oiE_matrix_nil (σ : Config d L) :
    matrix ([] : Chain d L) σ = identity d L := rfl

private theorem oiE_matrix_cons (f : Factor d L) (J : Chain d L) (σ : Config d L) :
    matrix (f :: J) σ = mul (factorValue false σ f) (matrix J σ) := rfl

private theorem oiE_matrix_cons_mult (C : Form d L) (J : Chain d L) (σ : Config d L) :
    matrix (Factor.mult C :: J) σ = mul (diag (C.value σ)) (matrix J σ) := rfl

private theorem oiE_matrix_append (J K : Chain d L) (σ : Config d L) :
    matrix (J ++ K) σ = mul (matrix J σ) (matrix K σ) := by
  induction J with
  | nil =>
    rw [List.nil_append, oiE_matrix_nil, oiE_mul_identity_left]
  | cons f J ih =>
    rw [List.cons_append, oiE_matrix_cons, oiE_matrix_cons, ih, oiE_mul_assoc]

private theorem oiE_matrix_single (C : Form d L) (σ : Config d L) :
    matrix [Factor.mult C] σ = diag (C.value σ) := by
  rw [oiE_matrix_cons, oiE_matrix_nil]
  exact oiE_mul_identity_right _

private theorem oiE_matrix_snoc (J : Chain d L) (C : Form d L) (σ : Config d L) :
    matrix (J ++ [Factor.mult C]) σ = mul (matrix J σ) (diag (C.value σ)) := by
  rw [oiE_matrix_append, oiE_matrix_single]

public theorem OiEDiagonal : Parisi.oiEDiagonalStatement := by
  unfold Parisi.oiEDiagonalStatement
  intro d L J C ψ
  constructor
  · funext σ
    simp only [applyChain]
    rw [oiE_matrix_snoc, oiE_act_mul, oiE_act_diag]
  · funext σ
    simp only [applyChain]
    rw [oiE_matrix_cons_mult, oiE_act_mul, oiE_act_diag]

end Parisi.OddIteration.Proofs
