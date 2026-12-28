module
public import Parisi.Replicas.Statements.Sampling

namespace Parisi.Replicas.Proofs

private lemma notMem_image_of_disjoint {n m : ℕ} (e : Fin n → ℕ) (r : Fin m → ℕ)
    (h : Disjoint (Set.range e) (Set.range r)) (i : Fin n) :
    e i ∉ Finset.univ.image r := by
  intro hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  exact Set.disjoint_left.mp h ⟨i, rfl⟩ ⟨j, hj⟩

private lemma mem_image_self {m : ℕ} (r : Fin m → ℕ) (j : Fin m) :
    r j ∈ Finset.univ.image r :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

public theorem RepSeparate : Parisi.RepSeparateStatement := by
  unfold Parisi.RepSeparateStatement
  intro X n m e r hdisj p
  constructor
  · funext i
    have h := notMem_image_of_disjoint e r hdisj i
    simp only [Parisi.sampleAt, Parisi.repSplice, h, ↓reduceIte]
  · funext j
    have h := mem_image_self r j
    simp only [Parisi.sampleAt, Parisi.repSplice, h, ↓reduceIte]

end Parisi.Replicas.Proofs
