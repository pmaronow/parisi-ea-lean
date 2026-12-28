module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

private theorem drop_extend {V : Type} [DecidableEq V] (i : V)
    (τ : Spin (Outside i)) (b : Bool) :
    dropSite i (extend i (τ, b)) = τ := by
  funext j
  simp [dropSite, extend, j.property]

private theorem at_extend {V : Type} [DecidableEq V] (i : V)
    (τ : Spin (Outside i)) (b : Bool) :
    extend i (τ, b) i = b := by
  simp [extend]

private theorem extend_split {V : Type} [DecidableEq V] (i : V) (σ : Spin V) :
    extend i (dropSite i σ, σ i) = σ := by
  funext j
  by_cases h : j = i
  · subst h
    simp [extend]
  · simp [extend, dropSite, h]

public theorem BranchExtension : Parisi.BranchExtensionStatement := by
  intro V _ i
  refine ⟨?_, fun τ b => ⟨drop_extend i τ b, at_extend i τ b⟩⟩
  refine ⟨?_, fun σ => ⟨(dropSite i σ, σ i), extend_split i σ⟩⟩
  rintro ⟨τ, b⟩ ⟨τ', b'⟩ hxy
  have h1 : τ = τ' := by
    have h := congrArg (dropSite i) hxy
    rwa [drop_extend, drop_extend] at h
  have h2 : b = b' :=
    (at_extend i τ b).symm.trans
      ((congrArg (fun σ : Spin V => σ i) hxy).trans (at_extend i τ' b'))
  rw [h1, h2]

end Parisi.Branch.Proofs
