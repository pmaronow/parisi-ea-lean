module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

private def xsEdgeImg {V : Type} (π : Equiv.Perm V) (e : Parisi.Edge V) : Parisi.Edge V :=
  ⟨Sym2.map π e.1, by rw [Sym2.isDiag_map π.injective]; exact e.2⟩

private def xsEdgeEquiv {V : Type} (π : Equiv.Perm V) : Parisi.Edge V ≃ Parisi.Edge V where
  toFun := xsEdgeImg π
  invFun := xsEdgeImg π.symm
  left_inv e := Subtype.ext (by
    change Sym2.map π.symm (Sym2.map π e.1) = e.1
    rw [Sym2.map_map, show (⇑π.symm ∘ ⇑π) = id from funext fun x => π.symm_apply_apply x]
    exact congrFun Sym2.map_id e.1)
  right_inv e := Subtype.ext (by
    change Sym2.map π (Sym2.map π.symm e.1) = e.1
    rw [Sym2.map_map, show (⇑π ∘ ⇑π.symm) = id from funext fun x => π.apply_symm_apply x]
    exact congrFun Sym2.map_id e.1)

public theorem XsLift : Parisi.XsLiftStatement := by
  intro d L π
  refine ⟨Equiv.sumCongr π (xsEdgeEquiv π), ?_⟩
  unfold Parisi.xsLift
  exact ⟨fun _ => rfl, fun e => ⟨xsEdgeEquiv π e, rfl, rfl⟩⟩

end Parisi.ExchangeScore.Proofs
