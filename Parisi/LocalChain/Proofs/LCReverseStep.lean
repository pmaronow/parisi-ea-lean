module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem mul_identity_right' {d : Dim} {L : Side} (F : Mat d L) :
    mul F (identity d L) = F := by
  funext x y
  simp [mul, identity]

private theorem matrix_singleton' {d : Dim} {L : Side} (f : Factor d L) (σ : Config d L)
    (q : Bool) : matrix [f] σ q = factorValue q σ f := by
  have h : matrix [f] σ q = mul (factorValue q σ f) (identity d L) := rfl
  rw [h]
  exact mul_identity_right' _

private theorem factor_symm' {d : Dim} {L : Side} (hconv : LCConvolutionStatement)
    (q : Bool) (hq : q = false → SpectrumFacts d L) (σ : Config d L) (f : Factor d L)
    (x y : Torus d L) : factorValue q σ f x y = factorValue q σ f y x := by
  cases f with
  | conv s =>
    show convolve s q x y = convolve s q y x
    exact (hconv s q hq).1 x y
  | mult C =>
    show diag (C.value σ) x y = diag (C.value σ) y x
    unfold diag
    by_cases h : x = y
    · subst h
      rfl
    · simp [h, Ne.symm h]

private theorem reverse_symm' {d : Dim} {L : Side} (happ : LCAppendStatement)
    (hconv : LCConvolutionStatement) (J : Chain d L) (σ : Config d L) (q : Bool)
    (hq : q = false → SpectrumFacts d L) :
    ∀ x y, matrix J.reverse σ q x y = matrix J σ q y x := by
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
    rw [List.reverse_cons, happ J.reverse [f] σ q, matrix_singleton']
    show ∑ z, matrix J.reverse σ q x z * factorValue q σ f z y =
      ∑ z, factorValue q σ f y z * matrix J σ q z x
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih x z, factor_symm' hconv q hq σ f z y]
    exact mul_comm _ _

public theorem LCReverseStep : Parisi.LCReverseStepStatement := by
  intro happ hconv d L J σ q hq x y
  exact reverse_symm' happ hconv J σ q hq x y

end Parisi.LocalChain.Proofs

public theorem Parisi.LCReverseStep : Parisi.LCReverseStepStatement :=
  Parisi.LocalChain.Proofs.LCReverseStep
