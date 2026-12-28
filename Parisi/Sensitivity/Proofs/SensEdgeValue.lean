module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem edgeEntry_mk_of_valid {V : Type} (K : Profile V) (hK : ValidProfile K)
    (i j : V) (e : Edge V) (he : e.val = s(i, j)) : edgeEntry K e = K i j := by
  unfold edgeEntry
  rw [he, Sym2.lift_mk]
  show (K i j + K j i) / 2 = K i j
  rw [hK.1 j i]
  ring

public theorem SensEdgeValue : Parisi.SensEdgeValueStatement := by
  intro p V _ _ K hK i j e he
  unfold amplitudes
  rw [Sum.elim_inr, edgeEntry_mk_of_valid K hK i j e he,
    Real.sq_sqrt (mul_nonneg p.ht.le (hK.2.1 i j))]

end Parisi.Sensitivity.Proofs
