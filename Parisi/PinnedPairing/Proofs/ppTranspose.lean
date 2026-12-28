module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem ppT_mul_identity_left (M : Mat d L) : mul (identity d L) M = M := by
  funext x y
  simp [mul, identity]

private theorem ppT_mul_identity_right (M : Mat d L) : mul M (identity d L) = M := by
  funext x y
  simp [mul, identity]

private theorem ppT_mul_assoc (A B C : Mat d L) : mul (mul A B) C = mul A (mul B C) := by
  funext x y
  simp only [mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem ppT_matrix_nil (σ : Config d L) (q : Bool) :
    matrix [] σ q = identity d L := rfl

private theorem ppT_matrix_cons (f : Factor d L) (J : Chain d L) (σ : Config d L) (q : Bool) :
    matrix (f :: J) σ q = mul (factorValue q σ f) (matrix J σ q) := rfl

private theorem ppT_matrix_append (A B : Chain d L) (σ : Config d L) (q : Bool) :
    matrix (A ++ B) σ q = mul (matrix A σ q) (matrix B σ q) := by
  induction A with
  | nil =>
    rw [List.nil_append, ppT_matrix_nil, ppT_mul_identity_left]
  | cons f A ih =>
    rw [List.cons_append, ppT_matrix_cons, ppT_matrix_cons, ih, ppT_mul_assoc]

private theorem ppT_matrix_single (f : Factor d L) (σ : Config d L) (q : Bool) :
    matrix [f] σ q = factorValue q σ f := by
  rw [ppT_matrix_cons, ppT_matrix_nil, ppT_mul_identity_right]

private theorem ppT_matrix_transpose (σ : Config d L) (J : Chain d L)
    (hs : ∀ (f : Factor d L) x y, factorValue false σ f x y = factorValue false σ f y x) :
    ∀ x y, matrix J.reverse σ false x y = matrix J σ false y x := by
  induction J with
  | nil =>
    intro x y
    show identity d L x y = identity d L y x
    unfold identity
    by_cases h : x = y
    · subst h
      rfl
    · simp [h, Ne.symm h]
  | cons f J ih =>
    intro x y
    rw [List.reverse_cons, ppT_matrix_append, ppT_matrix_single]
    show ∑ z, matrix J.reverse σ false x z * factorValue false σ f z y =
      ∑ z, factorValue false σ f y z * matrix J σ false z x
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih x z, hs f z y]
    ring

public theorem ppTranspose : Parisi.ppTransposeStatement := by
  unfold Parisi.ppTransposeStatement
  intro d L J σ hs X Y
  unfold Parisi.mean
  congr 1
  have key := ppT_matrix_transpose σ J hs
  simp only [Parisi.Spatial.act, key, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Parisi.PinnedPairing.Proofs
