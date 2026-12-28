module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

private theorem alTraceSum_tail_le (n : ℕ) (b s : ℕ → ℝ) (R : ℝ)
    (h : ∀ k ∈ Finset.Icc 1 n, s k ≤ b k + R) :
    (∑ k ∈ Finset.range n, s (k+1)) ≤ (∑ k ∈ Finset.range n, b (k+1)) + (n : ℝ) * R := by
  have h1 : (∑ k ∈ Finset.range n, s (k+1)) ≤ ∑ k ∈ Finset.range n, (b (k+1) + R) := by
    apply Finset.sum_le_sum
    intro k hk
    apply h
    rw [Finset.mem_Icc]
    have hk' := Finset.mem_range.mp hk
    constructor
    · omega
    · omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  exact h1

private theorem alTraceSum_split (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n+1), f k) = f 0 + ∑ k ∈ Finset.range n, f (k+1) := by
  rw [Finset.sum_range_succ']
  ring

private theorem alTraceSum_count (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (n : ℝ) * R ≤ ((n+1 : ℕ) : ℝ) * R := by
  apply mul_le_mul_of_nonneg_right _ hR
  push_cast
  linarith

public theorem ALTraceSum : Parisi.ALTraceSumStatement := by
  intro n b s e N R hR hb0 hs0 hstep he
  have hE : (∑ k ∈ Finset.range (n+1), e k) =
      (∑ k ∈ Finset.range (n+1), b k) + (∑ k ∈ Finset.range (n+1), s k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact he k (by omega)
  have hB := alTraceSum_split n b
  have hS := alTraceSum_split n s
  have htail := alTraceSum_tail_le n b s R (fun k hk => hstep k hk)
  have hnR := alTraceSum_count n R hR
  rw [hE, hS, hB]
  linarith

end Parisi.AuxLevel.Proofs
