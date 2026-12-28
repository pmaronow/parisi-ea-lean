module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem energy_edge_sum {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (hIBP : Parisi.SensLinearIBPStatement) :
    Parisi.sensEnergyAt a =
      ∑ e : Parisi.Edge V, a (Sum.inr e) * a (Sum.inr e) * (1 - Parisi.sensQ a (Sum.inr e)) := by
  unfold Parisi.sensEnergyAt
  rw [hIBP V a (Parisi.sensBonds a), Fintype.sum_sum_type]
  simp only [Parisi.sensBonds, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    zero_add]

private theorem energy_double_sum {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (hK : Parisi.ValidProfile K)
    (hDouble : Parisi.SensDoubleStatement) (hEV : Parisi.SensEdgeValueStatement)
    (hEQ : Parisi.SensEdgeQStatement) (hReal : Parisi.SensRealizedStatement) :
    2 * ∑ e : Parisi.Edge V, Parisi.amplitudes p K (Sum.inr e) *
          Parisi.amplitudes p K (Sum.inr e) *
          (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inr e)) =
      ∑ i, ∑ j, p.t * K i j * (1 - Parisi.Local.pairQ p K i j) := by
  refine hDouble V (fun i j => p.t * K i j * (1 - Parisi.Local.pairQ p K i j))
    (fun e => Parisi.amplitudes p K (Sum.inr e) * Parisi.amplitudes p K (Sum.inr e) *
      (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inr e))) ?_ ?_
  · intro i
    show p.t * K i i * (1 - Parisi.Local.pairQ p K i i) = 0
    rw [hK.2.2 i, mul_zero, zero_mul]
  · intro i j e he
    show Parisi.amplitudes p K (Sum.inr e) * Parisi.amplitudes p K (Sum.inr e) *
        (1 - Parisi.sensQ (Parisi.amplitudes p K) (Sum.inr e)) =
      p.t * K i j * (1 - Parisi.Local.pairQ p K i j)
    rw [← hEV p V K hK i j e he, hEQ hReal p V K i j e he]
    ring

public theorem SensEnergySumStep : Parisi.SensEnergySumStepStatement := by
  unfold Parisi.SensEnergySumStepStatement Parisi.SensEnergySumStatement
  intro hDouble hEV hEQ hReal hIBP p V _ _ K hK
  rw [energy_edge_sum (Parisi.amplitudes p K) hIBP]
  exact energy_double_sum p K hK hDouble hEV hEQ hReal

end Parisi.Sensitivity.Proofs
