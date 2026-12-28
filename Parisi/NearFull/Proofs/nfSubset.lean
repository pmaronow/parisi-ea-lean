module
public import Parisi.NearFull.Statements.Transfer

@[expose] public section
noncomputable section

namespace Parisi.NearFull.Proofs

variable {V : Type}

private theorem nfLeft_sumCompl [DecidableEq V] (s : Finset V) (i : s) :
    Parisi.nfLeft (Equiv.sumCompl (fun x : V => x ∈ s)) i = i.val := by
  show Equiv.sumCompl (fun x : V => x ∈ s) (Sum.inl i) = i.val
  exact Equiv.sumCompl_apply_inl i

private theorem nfRight_sumCompl [DecidableEq V] (s : Finset V) (k : {i : V // i ∉ s}) :
    Parisi.nfRight (Equiv.sumCompl (fun x : V => x ∈ s)) k = k.val := by
  show Equiv.sumCompl (fun x : V => x ∈ s) (Sum.inr k) = k.val
  exact Equiv.sumCompl_apply_inr k

private theorem restored_retained [DecidableEq V] (K : Parisi.Profile V) (α : ℝ) (s : Finset V)
    (i j : s) :
    Parisi.Local.restored K α s i.val j.val = Parisi.Local.retained K α s i j := by
  unfold Parisi.Local.restored Parisi.Local.retained
  simp [i.property, j.property]

private theorem restored_outside_left [DecidableEq V] (K : Parisi.Profile V) (α : ℝ)
    (s : Finset V) (k : {i : V // i ∉ s}) (j : V) :
    Parisi.Local.restored K α s k.val j = 0 := by
  unfold Parisi.Local.restored
  simp [k.property]

private theorem restored_outside_right [DecidableEq V] (K : Parisi.Profile V) (α : ℝ)
    (s : Finset V) (i : V) (k : {i : V // i ∉ s}) :
    Parisi.Local.restored K α s i k.val = 0 := by
  unfold Parisi.Local.restored
  simp [k.property]

public theorem nfSubset : Parisi.nfSubsetStatement := by
  intro V inst K α s
  refine ⟨Equiv.sumCompl (fun x : V => x ∈ s), fun i => nfLeft_sumCompl s i, ?_, ?_, ?_⟩
  · intro i j
    rw [nfLeft_sumCompl s i, nfLeft_sumCompl s j]
    exact restored_retained K α s i j
  · intro k j
    rw [nfRight_sumCompl s k]
    exact restored_outside_left K α s k j
  · intro i k
    rw [nfRight_sumCompl s k]
    exact restored_outside_right K α s i k

end Parisi.NearFull.Proofs
