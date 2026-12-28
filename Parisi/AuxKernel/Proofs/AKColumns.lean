module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open Parisi

section Columns

variable {V : Type}

private def sym2Perm (π : Equiv.Perm V) : Sym2 V ≃ Sym2 V where
  toFun z := Sym2.map π z
  invFun z := Sym2.map π.symm z
  left_inv z := by
    induction z using Sym2.ind with
    | h a b => simp only [Sym2.map_mk, Equiv.symm_apply_apply]
  right_inv z := by
    induction z using Sym2.ind with
    | h a b => simp only [Sym2.map_mk, Equiv.apply_symm_apply]

private theorem sym2Perm_isDiag (π : Equiv.Perm V) (z : Sym2 V) :
    (Sym2.map π z).IsDiag ↔ z.IsDiag :=
  Sym2.isDiag_map π.injective

private def edgePerm (π : Equiv.Perm V) : Edge V ≃ Edge V :=
  Equiv.subtypeEquiv (sym2Perm π) fun z => (not_congr (sym2Perm_isDiag π z)).symm

private def featPerm (π : Equiv.Perm V) : Equiv.Perm (Features V) :=
  Equiv.sumCongr π (edgePerm π)

private theorem edgeSign_map (π : Equiv.Perm V) (σ : Spin V) (z : Sym2 V)
    (hz : ¬ z.IsDiag) (hz' : ¬ (Sym2.map π z).IsDiag) :
    edgeSign (σ ∘ π) ⟨z, hz⟩ = edgeSign σ ⟨Sym2.map π z, hz'⟩ := by
  induction z using Sym2.ind with
  | h a b => rfl

private theorem feature_perm (π : Equiv.Perm V) (σ : Spin V) (j : Features V) :
    feature (σ ∘ π) j = feature σ (featPerm π j) := by
  rcases j with v | ⟨z, hz⟩
  · rfl
  · exact edgeSign_map π σ z hz (fun h => hz ((sym2Perm_isDiag π z).mp h))

private theorem amplitudes_perm (π : Equiv.Perm V) (p : Parameters) (K : Profile V)
    (hK : ∀ x y, K (π x) (π y) = K x y) (j : Features V) :
    amplitudes p K (featPerm π j) = amplitudes p K j := by
  rcases j with v | ⟨z, hz⟩
  · rfl
  · induction z using Sym2.ind with
    | h x y =>
      show Real.sqrt (p.t * ((K (π x) (π y) + K (π y) (π x)) / 2)) =
        Real.sqrt (p.t * ((K x y + K y x) / 2))
      rw [hK x y, hK y x]

end Columns

public theorem AKColumns : Parisi.AKColumnsStatement := by
  intro V π
  exact ⟨featPerm π, fun σ j => feature_perm π σ j,
    fun p K hK j => amplitudes_perm π p K hK j⟩

end Parisi.AuxKernel.Proofs
