module
public import Parisi.PinRemoval.Statements.Marks

namespace Parisi.PinRemoval.Proofs

private theorem child_mem_nodes {d : Dim} {S : Finset (Parisi.Spatial.Leaves d)}
    (a : Parisi.Spatial.Leaves d) (ha : a ∈ S) (i : Fin (Parisi.Spatial.depth d)) :
    (⟨i, Parisi.Cascade.child a i⟩ : Parisi.PinRemoval.Node d) ∈ Parisi.PinRemoval.nodes S := by
  unfold Parisi.PinRemoval.nodes
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private theorem visits_of_mem {d : Dim} (S : Finset (Parisi.Spatial.Leaves d)) :
    Parisi.PinRemoval.visits S := by
  intro a g
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun i _ => (⟨⟨i, Parisi.Cascade.child a.val i⟩, child_mem_nodes a.val a.2 i⟩ :
      ↥(Parisi.PinRemoval.nodes S))) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun q : ↥(Parisi.PinRemoval.nodes S) => q.val.1.val) h)
  · rintro ⟨⟨k, β⟩, hmem⟩ hq
    rw [Finset.mem_filter] at hq
    obtain ⟨_, hβ⟩ := hq
    dsimp only at hβ
    subst hβ
    exact ⟨k, Finset.mem_univ _, rfl⟩
  · intro i _
    rfl

public theorem pinRemovalVisit : Parisi.pinRemovalVisitStatement := by
  unfold Parisi.pinRemovalVisitStatement
  intro d S
  exact visits_of_mem S

end Parisi.PinRemoval.Proofs
