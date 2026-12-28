module
public import Parisi.RetentionIdentity.Statements.Transport

namespace Parisi.RetentionIdentity.Proofs

private theorem sym2_map_equiv_not_isDiag {V W : Type} (e : V ≃ W) (b : Parisi.Edge V) :
    ¬ (Sym2.map e b.val).IsDiag := by
  rw [Sym2.isDiag_map e.injective]
  exact b.property

private def edgeMapEquiv {V W : Type} (e : V ≃ W) (b : Parisi.Edge V) : Parisi.Edge W :=
  ⟨Sym2.map e b.val, sym2_map_equiv_not_isDiag e b⟩

private theorem edgeMapEquiv_symm_left {V W : Type} (e : V ≃ W) (b : Parisi.Edge V) :
    edgeMapEquiv e.symm (edgeMapEquiv e b) = b := by
  apply Subtype.ext
  simp [edgeMapEquiv, Sym2.map_map]

private theorem edgeMapEquiv_symm_right {V W : Type} (e : V ≃ W) (b : Parisi.Edge W) :
    edgeMapEquiv e (edgeMapEquiv e.symm b) = b := by
  apply Subtype.ext
  simp [edgeMapEquiv, Sym2.map_map]

public theorem riEdgeEquiv : Parisi.riEdgeEquivStatement := by
  intro V W e
  exact ⟨⟨edgeMapEquiv e, edgeMapEquiv e.symm,
    edgeMapEquiv_symm_left e, edgeMapEquiv_symm_right e⟩, fun _ => rfl⟩

end Parisi.RetentionIdentity.Proofs
