module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

open Parisi

variable {U V : Type}

private theorem nfbs_entry (f : U ↪ V) (A : Profile U) (B : Profile V)
    (hB : ∀ i j, B (f i) (f j) = A i j) (d : Edge U) :
    edgeEntry B (nfEdges f d) = edgeEntry A d := by
  obtain ⟨s, hs⟩ := d
  induction s using Sym2.inductionOn with
  | hf i j =>
    show (B (f i) (f j) + B (f j) (f i)) / 2 = (A i j + A j i) / 2
    rw [hB i j, hB j i]

private theorem nfbs_sign (σ : V → Bool) (f : U ↪ V) (d : Edge U) :
    edgeSign σ (nfEdges f d) = edgeSign (σ ∘ f) d := by
  obtain ⟨s, hs⟩ := d
  induction s using Sym2.inductionOn with
  | hf i j => rfl

private theorem nfbs_noise (f : U ↪ V) (z : Noise V) (d : Edge U) :
    nfNoise f z (Sum.inr d) = z (Sum.inr (nfEdges f d)) := rfl

public theorem nfBondSum : Parisi.nfBondSumStatement := by
  intro p U V _ _ _ _ f A B hB hzero z σ
  unfold nfBonds
  refine (Fintype.sum_of_injective (nfEdges f) (nfEdges f).injective
    (fun d : Edge U => Real.sqrt (p.t * edgeEntry A d) * nfNoise f z (Sum.inr d) *
      edgeSign (σ ∘ f) d)
    (fun e : Edge V => Real.sqrt (p.t * edgeEntry B e) * z (Sum.inr e) * edgeSign σ e)
    ?_ ?_).symm
  · intro e he
    rw [hzero e he]
    simp
  · intro d
    rw [nfbs_entry f A B hB d, nfbs_noise f z d, ← nfbs_sign σ f d]

end Parisi.NearFull.Proofs
