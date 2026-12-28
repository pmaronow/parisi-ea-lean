module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

private theorem edgeEntry_forget_eq {V : Type} (K : Parisi.Profile V)
    (hK : ∀ x y, K x y = K y x) (x : Parisi.NFOrdered V) :
    Parisi.edgeEntry K (Parisi.nfForget x) = K x.val.1 x.val.2 := by
  simp only [Parisi.edgeEntry, Parisi.nfForget, Sym2.lift_mk]
  rw [hK x.val.2 x.val.1]
  ring

private theorem amplitude_forget {V : Type} (p : Parisi.Parameters) (K : Parisi.Profile V)
    (hK : ∀ x y, K x y = K y x) (x : Parisi.NFOrdered V) :
    Parisi.amplitudes p K (.inr (Parisi.nfForget x)) = Real.sqrt (p.t * K x.val.1 x.val.2) := by
  unfold Parisi.amplitudes
  rw [Sum.elim_inr, edgeEntry_forget_eq K hK x]

public theorem nfEdgeDelta : Parisi.nfEdgeDeltaStatement := by
  unfold Parisi.nfEdgeDeltaStatement
  intro p V K B hK hB
  obtain ⟨hKs, -, hKd⟩ := hK
  obtain ⟨hBs, -, hBd⟩ := hB
  refine ⟨fun i => ?_, fun x => ?_⟩
  · unfold Parisi.nfDelta
    rw [hKd i, hBd i]
    simp
  · unfold Parisi.nfDelta
    rw [amplitude_forget p K hKs x, amplitude_forget p B hBs x]

end Parisi.NearFull.Proofs
