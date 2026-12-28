module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

private theorem tfAtomTerm_eq {d : Dim} {L : Side} {n : ℕ} (x : Torus d L)
    (σ τ : Config d L) (hστ : ∀ i < n, σ i = τ i) (a : Atom d L)
    (ha : AtSites n a.offsets a.test) :
    a.scalar * a.test (move σ x) = a.scalar * a.test (move τ x) := by
  have h : a.test (move σ x) = a.test (move τ x) := by
    apply ha
    intro i hi y _
    exact congrFun (hστ i hi) (x + y)
  rw [h]

private theorem tfFormValue_first {d : Dim} {L : Side} (F : Form d L) (n R : ℕ)
    (hF : F.Valid n R) (x : Torus d L) :
    First n (fun σ => F.value σ x) := by
  intro σ τ hστ
  show (F.atoms.map (fun a => a.scalar * a.test (move σ x))).sum
      = (F.atoms.map (fun a => a.scalar * a.test (move τ x))).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact tfAtomTerm_eq x σ τ hστ a (hF a ha).2.1

public theorem TayFormFirst : Parisi.TayFormFirstStatement := by
  intro d L
  unfold Parisi.tayFormFirst FieldFirst
  intro U n R hU x
  exact tfFormValue_first U n R hU x

end Parisi.TaylorExpansion.Proofs
