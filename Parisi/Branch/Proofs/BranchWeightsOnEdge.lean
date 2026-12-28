module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi.Branch

private theorem edgeEntry_oldEdge_eq {V : Type} (K : Parisi.Profile V) (i : V)
    (e : Parisi.Edge (Parisi.Local.Outside i)) :
    Parisi.edgeEntry K (oldEdge i e) = Parisi.edgeEntry (Parisi.cavityProfile K i) e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.inductionOn with
  | _ a b => rfl

private theorem edgeSign_oldEdge_eq {V : Type} (σ : Parisi.Spin V) (i : V)
    (e : Parisi.Edge (Parisi.Local.Outside i)) :
    Parisi.edgeSign σ (oldEdge i e) = Parisi.edgeSign (dropSite i σ) e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.inductionOn with
  | _ a b => rfl

private theorem edgeEntry_newEdge_eq {V : Type} (K : Parisi.Profile V)
    (hK : Parisi.ValidProfile K) (i : V) (j : Parisi.Local.Outside i) :
    Parisi.edgeEntry K (newEdge i j) = K i j.val := by
  have hsym : K j.val i = K i j.val := hK.1 j.val i
  show (K i j.val + K j.val i) / 2 = K i j.val
  rw [hsym]
  ring

public theorem BranchWeightsOnEdge : Parisi.BranchWeightsOnEdgeStatement := by
  unfold Parisi.BranchWeightsOnEdgeStatement
  intro V K i hK
  exact ⟨fun e => edgeEntry_oldEdge_eq K i e,
    fun j => edgeEntry_newEdge_eq K hK i j,
    fun σ => ⟨fun e => edgeSign_oldEdge_eq σ i e, fun j => rfl⟩⟩

end Parisi.Branch.Proofs
