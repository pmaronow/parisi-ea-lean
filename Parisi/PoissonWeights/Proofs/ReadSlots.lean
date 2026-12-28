module
public import Parisi.PoissonWeights.Statements.Slots

namespace Parisi.PoissonWeights.Proofs

open Parisi.Cascade Parisi.PoissonWeights

private lemma pos_of_ofReal_badCost_eq_zero (x : ℝ)
    (h : ENNReal.ofReal (badCost x) = 0) : 0 < x := by
  unfold badCost at h
  by_contra hx
  simp only [hx, ↓reduceIte] at h
  simp at h

private lemma row_sum_zero (e : Cloud) (h : cloudSum badCost e = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (e n).1, ENNReal.ofReal (badCost ((e n).2 j)) = 0 := by
  unfold cloudSum at h
  exact (ENNReal.tsum_eq_zero.mp h) n

private lemma jump_pair (e : Cloud) (n k : ℕ) :
    jump e (Nat.pair n k) =
      if k < (e n).1 then ENNReal.ofReal (max ((e n).2 k) 0) else 0 := by
  unfold jump
  rw [Nat.unpair_pair]

public theorem ReadSlots : Parisi.PoissonWeights.ReadSlotsStatement := by
  unfold ReadSlotsStatement
  intro e h
  unfold correctSlots
  intro n k
  have hrow := row_sum_zero e h n
  by_cases hk : k < (e n).1
  · have hmem : k ∈ Finset.range (e n).1 := Finset.mem_range.mpr hk
    have hterm : ENNReal.ofReal (badCost ((e n).2 k)) = 0 :=
      (Finset.sum_eq_zero_iff.mp hrow) k hmem
    have hpos : 0 < (e n).2 k := pos_of_ofReal_badCost_eq_zero _ hterm
    have hj : jump e (Nat.pair n k) = ENNReal.ofReal ((e n).2 k) := by
      rw [jump_pair]
      simp only [hk, ↓reduceIte, max_eq_left hpos.le]
    simp only [hk, ↓reduceIte]
    exact ⟨hpos, hj⟩
  · simp only [hk, ↓reduceIte]
    rw [jump_pair]
    simp only [hk, ↓reduceIte]

end Parisi.PoissonWeights.Proofs
