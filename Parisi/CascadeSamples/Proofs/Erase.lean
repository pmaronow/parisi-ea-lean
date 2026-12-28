module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

public theorem Erase : Parisi.CascadeSamples.EraseStatement := by
  intro n hn g
  apply Finset.sum_bij (fun (i : Fin n) _ => i.val)
  · intro a ha
    rw [Finset.mem_erase] at ha
    rw [Finset.mem_Ico]
    constructor
    · have h0 : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
      omega
    · exact a.isLt
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    rw [Finset.mem_Ico] at hb
    refine ⟨⟨b, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  · intro a _
    rfl

end Parisi.CascadeSamples.Proofs
