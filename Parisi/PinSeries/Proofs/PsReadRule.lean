module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

public theorem PsReadRule : Parisi.PsReadRuleStatement := by
  intro hSpin hTuple hPos hBase hPin hProd d L I J _ _ A w B hw n q U hU z
  obtain ⟨hP, hS⟩ := hPin hSpin hPos hBase d L I J A w B hw z
  have hT := hTuple d L n U hU (Parisi.psG A w z)
  unfold Parisi.psRead
  rw [hT, hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hprod := hProd hPos hBase d L I J A w B hw n q v z
  dsimp only at hprod
  simp only [hS]
  rw [mul_left_comm, hprod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

end Parisi.PinSeries.Proofs
