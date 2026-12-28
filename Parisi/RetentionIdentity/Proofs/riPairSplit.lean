module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

private theorem riPairSplit_neg_eq {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (f : Finset V → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset V => i ∉ s), f s =
      ∑ s ∈ Finset.univ.filter (fun s : Finset V => i ∈ s), f (s.erase i) := by
  refine Finset.sum_bij' (fun s _ => insert i s) (fun t _ => t.erase i) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact Finset.mem_insert_self i s
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    simp
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.erase_insert hs
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.insert_erase ht
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    show f s = f ((insert i s).erase i)
    rw [Finset.erase_insert hs]

public theorem riPairSplit : Parisi.riPairSplitStatement := by
  intro V _ _ i f
  have key :
      (∑ s : Finset V, if i ∈ s then f s + f (s.erase i) else 0) =
        ∑ s ∈ Finset.univ.filter (fun s : Finset V => i ∈ s), (f s + f (s.erase i)) :=
    (Finset.sum_filter (fun s : Finset V => i ∈ s) (fun s => f s + f (s.erase i))).symm
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun s : Finset V => i ∈ s) f
  have h2 := riPairSplit_neg_eq i f
  rw [key, Finset.sum_add_distrib, ← h2]
  exact h1.symm

end Parisi.RetentionIdentity.Proofs
