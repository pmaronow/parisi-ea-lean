module
public import Parisi.Replicas.Statements.Sampling

namespace Parisi.Replicas.Proofs

public theorem RepSpliceBox : Parisi.RepSpliceBoxStatement := by
  intro X D S B
  ext p
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_filter,
    repSplice]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi.1
      simpa [hi.2] using this
    · have := h i hi.1
      simpa [hi.2] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hd : i ∈ D
    · simpa [hd] using h2 i ⟨hi, hd⟩
    · simpa [hd] using h1 i ⟨hi, hd⟩

end Parisi.Replicas.Proofs
