module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open MeasureTheory

private lemma one_le_two_mul_cast (m : ℕ) (hm : 4 ≤ m) :
    (1 : ENNReal) ≤ ((2 * m : ℕ) : ENNReal) := by
  exact_mod_cast (show 1 ≤ 2 * m by omega)

public theorem LCHighMinkowski : Parisi.LCHighMinkowskiStatement := by
  unfold Parisi.LCHighMinkowskiStatement
  intro d L μ m h a F hm hmem hle
  have hp : (1 : ENNReal) ≤ ((2 * m : ℕ) : ENNReal) := one_le_two_mul_cast m hm
  have hsum := lpNorm_sum_le (μ := μ) (p := ((2 * m : ℕ) : ENNReal))
    (s := Finset.range h) (f := F)
    (fun j hj => hmem j (Finset.mem_range.mp hj)) hp
  have hbound : ∑ j ∈ Finset.range h, lpNorm (F j) ((2 * m : ℕ) : ENNReal) μ
      ≤ ∑ j ∈ Finset.range h, a :=
    Finset.sum_le_sum fun j hj => hle j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  exact le_trans hsum hbound

end Parisi.LocalChain.Proofs
