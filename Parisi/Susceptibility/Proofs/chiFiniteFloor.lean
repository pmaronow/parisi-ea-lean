module
public import Parisi.Susceptibility.Statements.Estimates

namespace Parisi.Susceptibility.Proofs

private lemma card_mul_eq_sum_const {V : Type} (S : Finset V) (c : ℝ) :
    (S.card : ℝ) * c = ∑ _z ∈ S, c := by
  rw [Finset.sum_const, nsmul_eq_mul]

public theorem chiFiniteFloor : Parisi.chiFiniteFloorStatement := by
  intro V S f c hc hf
  rw [card_mul_eq_sum_const S c, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc)]
  exact Finset.sum_le_sum fun z hz => ENNReal.ofReal_le_ofReal (hf z hz)

end Parisi.Susceptibility.Proofs
