module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

public theorem StJointSigned : Parisi.StJointSignedStatement := by
  intro d L R U hR hU
  obtain ⟨πR, εR, hεR, hR'⟩ := hR
  obtain ⟨πU, εU, hεU, hU'⟩ := hU
  refine ⟨Equiv.sumCongr πR (Equiv.prodCongr (Equiv.refl _) πU),
    Sum.elim εR (fun j => εU j.2), ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact hεR i
    | inr j => exact hεU j.2
  · intro z i
    cases i with
    | inl i =>
      simp only [Parisi.ST.jointMap, Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl]
      rw [hR']
      rfl
    | inr j =>
      simp only [Parisi.ST.jointMap, Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.prodCongr_apply]
      rw [hU']
      rfl

end Parisi.SingleTransfer.Proofs
