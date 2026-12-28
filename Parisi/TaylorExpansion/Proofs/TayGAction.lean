module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem act_mul_apply (A B : Mat d L) (v : Vec d L) :
    act (mul A B) v = act A (act B v) := by
  funext x
  simp only [act, mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem act_identity_apply (v : Vec d L) : act (identity d L) v = v := by
  funext x
  simp [act, identity]

private theorem act_diag_apply (u v : Vec d L) :
    act (diag u) v = fun x => u x * v x := by
  funext x
  simp [act, diag]

private theorem matrix_cons_eq (f : Factor d L) (J : Chain d L) (σ : Config d L) :
    matrix (f :: J) σ false = mul (factorValue false σ f) (matrix J σ false) := rfl

private theorem matrix_nil_eq (σ : Config d L) :
    matrix ([] : Chain d L) σ false = identity d L := rfl

private theorem act_matrix_append (J K : Chain d L) (σ : Config d L) (v : Vec d L) :
    act (matrix (J ++ K) σ false) v =
      act (matrix J σ false) (act (matrix K σ false) v) := by
  induction J with
  | nil =>
    rw [List.nil_append, matrix_nil_eq, act_identity_apply]
  | cons f J ih =>
    rw [List.cons_append, matrix_cons_eq, matrix_cons_eq, act_mul_apply, ih, act_mul_apply]

private theorem act_mult_apply (M : Form d L) (σ : Config d L) (v : Vec d L) :
    act (matrix [(Factor.mult M : Factor d L)] σ false) v =
      fun y => M.value σ y * v y := by
  rw [matrix_cons_eq, act_mul_apply, matrix_nil_eq, act_identity_apply]
  exact act_diag_apply (M.value σ) v

private theorem act_mult_conv_apply (M : Form d L) (s : Torus d L) (σ : Config d L)
    (v : Vec d L) :
    act (matrix [(Factor.mult M : Factor d L), Factor.conv s] σ false) v =
      fun y => M.value σ y * act (convolve s) v y := by
  rw [matrix_cons_eq, act_mul_apply, matrix_cons_eq, act_mul_apply, matrix_nil_eq,
    act_identity_apply]
  exact act_diag_apply (M.value σ) (act (convolve s) v)

public theorem TayGAction : Parisi.TayGActionStatement := by
  unfold Parisi.TayGActionStatement
  intro d L
  unfold Parisi.tayGAction
  intro J M s f σ x
  constructor
  · show act (matrix (J ++ [(Factor.mult M : Factor d L)]) σ false) (f σ) x = _
    rw [act_matrix_append, act_mult_apply]
    show ∑ y, matrix J σ false x y * (M.value σ y * f σ y) = _
    exact Finset.sum_congr rfl fun y _ => by ring
  · show act (matrix (J ++ [(Factor.mult M : Factor d L), Factor.conv s]) σ false) (f σ) x = _
    rw [act_matrix_append, act_mult_conv_apply]
    show ∑ y, matrix J σ false x y * (M.value σ y * act (convolve s) (f σ) y) = _
    exact Finset.sum_congr rfl fun y _ => by ring

end Parisi.TaylorExpansion.Proofs
