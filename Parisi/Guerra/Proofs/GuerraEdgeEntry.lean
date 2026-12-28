module
public import Parisi.Guerra.Statements.Coordinates

namespace Parisi.Guerra.Proofs

private theorem edgeEntry_skK_mk (V : Type) [Fintype V] [DecidableEq V] (i j : V)
    (h : ¬ (s(i, j) : Sym2 V).IsDiag) :
    edgeEntry (skK V) ⟨s(i, j), h⟩ = (Fintype.card V : ℝ)⁻¹ := by
  have hij : i ≠ j := fun hh => h (Sym2.mk_isDiag_iff.mpr hh)
  have hji : j ≠ i := hij.symm
  unfold edgeEntry skK
  simp only [Sym2.lift_mk, hij, hji, ↓reduceIte, add_self_div_two]

public theorem GuerraEdgeEntry : Parisi.GuerraEdgeEntryStatement := by
  intro V _ _ e
  obtain ⟨e, he⟩ := e
  revert he
  induction e using Sym2.inductionOn with
  | hf i j => intro h; exact edgeEntry_skK_mk V i j h

end Parisi.Guerra.Proofs
