module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

public theorem faFieldGauge : Parisi.faFieldGaugeStatement := by
  unfold Parisi.faFieldGaugeStatement
  intro V _ _ p K σ z i
  refine ⟨?_, ?_⟩
  · simp only [Parisi.Local.gaugeNoise, Parisi.feature, Sum.elim_inl]
    ring
  · unfold Parisi.faY Parisi.Local.fieldAtSite
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Parisi.faBond
    split_ifs with h
    · simp only [Parisi.Local.gaugeNoise, Parisi.feature, Parisi.edgeSign, Sum.elim_inr,
        Sym2.lift_mk]
      ring
    · ring

end Parisi.Factor.Proofs
