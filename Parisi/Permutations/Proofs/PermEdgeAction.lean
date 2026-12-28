module
public import Parisi.Permutations.Statements.Relabel

namespace Parisi.Permutations.Proofs

private theorem map_not_isDiag {V : Type} (σ : Equiv.Perm V) {e : Sym2 V}
    (he : ¬ e.IsDiag) : ¬ (Sym2.map σ e).IsDiag := by
  rw [Sym2.isDiag_map σ.injective]
  exact he

private theorem map_symm_map {V : Type} (σ : Equiv.Perm V) (z : Sym2 V) :
    Sym2.map σ.symm (Sym2.map σ z) = z := by
  induction z using Sym2.ind
  simp

private theorem map_map_symm {V : Type} (σ : Equiv.Perm V) (z : Sym2 V) :
    Sym2.map σ (Sym2.map σ.symm z) = z := by
  induction z using Sym2.ind
  simp

public theorem PermEdgeAction : Parisi.PermEdgeActionStatement := by
  intro V π
  refine ⟨{ toFun := fun e => ⟨Sym2.map π e.val, map_not_isDiag π e.property⟩
            invFun := fun e => ⟨Sym2.map π.symm e.val, map_not_isDiag π.symm e.property⟩
            left_inv := fun e => Subtype.ext (map_symm_map π e.val)
            right_inv := fun e => Subtype.ext (map_map_symm π e.val) }, fun e => rfl⟩

end Parisi.Permutations.Proofs
