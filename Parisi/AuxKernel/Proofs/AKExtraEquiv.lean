module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private lemma leafField_akPullTree (π : Equiv.Perm (Torus d L)) (τ : Tree d L) (α : Leaves d) :
    leafField (akPullTree π τ) α = leafField τ α ∘ π := by
  funext x
  rfl

private lemma twist_comp_perm (π : Equiv.Perm (Torus d L)) (a y : Vec d L)
    (σ : Spin (Torus d L)) :
    twist (a ∘ π) (y ∘ π) (σ ∘ π) = twist a y σ := by
  unfold twist
  exact Equiv.sum_comp π (fun z => a z * y z * sign (σ z))

public theorem AKExtraEquiv : Parisi.AKExtraEquivStatement := by
  unfold Parisi.AKExtraEquivStatement
  intro d L π a τ σ
  unfold extra
  congr 1
  funext α
  rw [leafField_akPullTree, twist_comp_perm]

end Parisi.AuxKernel.Proofs
