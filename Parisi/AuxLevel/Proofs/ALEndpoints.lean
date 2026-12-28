module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

public theorem ALEndpoints : Parisi.ALEndpointsStatement := by
  unfold Parisi.ALEndpointsStatement
  intro n b m N R hn hR hb hm hedge

  have hsplit : (∑ j ∈ Finset.range (n+1), b j)
      = (∑ j ∈ Finset.range n, b (j+1)) + b 0 :=
    Finset.sum_range_succ' b n

  have hpair : (∑ j ∈ Finset.range n, (b j + b (j+1)))
      ≤ ∑ j ∈ Finset.range n, (m j + 2 * R) :=
    Finset.sum_le_sum (fun j hj => hedge j (Finset.mem_range.mp hj))
  have hpair' : (∑ j ∈ Finset.range n, (b j + b (j+1)))
      = (∑ j ∈ Finset.range n, b j) + ∑ j ∈ Finset.range n, b (j+1) := by
    rw [Finset.sum_add_distrib]
  have hconst : (∑ j ∈ Finset.range n, (m j + 2 * R))
      = (∑ j ∈ Finset.range n, m j) + (n : ℝ) * (2 * R) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

  have h0 : b 0 ≤ ∑ j ∈ Finset.range n, b j :=
    Finset.single_le_sum (f := b)
      (fun j hj => hb j (Nat.le_of_lt (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (by omega))
  have key : 2 * ((n+1 : ℕ) : ℝ) * R = (n : ℝ) * (2 * R) + 2 * R := by
    push_cast
    ring
  have hextra : 0 ≤ 2 * R := by linarith
  rw [key]
  linarith

end Parisi.AuxLevel.Proofs
