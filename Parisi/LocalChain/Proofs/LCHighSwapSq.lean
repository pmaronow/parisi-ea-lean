module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem swapSq_term {d : Dim} {L : Side} (c v : Vec d L) (t y : Torus d L)
    (hv : ∀ x y, |v x - v y| ≤ 2) :
    ((c y - c (y + t)) * (v y - v (y + t))) ^ 2 ≤ 8 * (c y ^ 2 + c (y + t) ^ 2) := by
  have hb : (v y - v (y + t)) ^ 2 ≤ 4 := by
    have h := abs_le.mp (hv y (y + t))
    nlinarith [h.1, h.2]
  have ha : (c y - c (y + t)) ^ 2 ≤ 2 * (c y ^ 2 + c (y + t) ^ 2) := by
    nlinarith [sq_nonneg (c y + c (y + t))]
  have h0 : 0 ≤ (c y - c (y + t)) ^ 2 := sq_nonneg _
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hb h0]

private theorem swapSq_shift {d : Dim} {L : Side} (c : Vec d L) (t : Torus d L) :
    ∑ y, c (y + t) ^ 2 = ∑ y, c y ^ 2 :=
  Equiv.sum_comp (Equiv.addRight t) (fun x => c x ^ 2)

private theorem swapSq_sum_le {d : Dim} {L : Side} (c v : Vec d L) (t : Torus d L)
    (hv : ∀ x y, |v x - v y| ≤ 2) :
    ∑ y, ((c y - c (y + t)) * (v y - v (y + t))) ^ 2 ≤ 16 * sizeSq c := by
  calc ∑ y, ((c y - c (y + t)) * (v y - v (y + t))) ^ 2
      ≤ ∑ y, 8 * (c y ^ 2 + c (y + t) ^ 2) :=
        Finset.sum_le_sum fun y _ => swapSq_term c v t y hv
    _ = 16 * sizeSq c := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, swapSq_shift c t]
        unfold sizeSq
        ring

public theorem LCHighSwapSq : Parisi.LCHighSwapSqStatement := by
  intro d L c v t B hc hv
  have hN := swapSq_sum_le c v t hv
  have h4 : (2 * Real.sqrt B) ^ 2 = 4 * Real.sqrt B ^ 2 := by ring
  rw [h4] at hc
  have h8 : (8 * Real.sqrt B) ^ 2 = 16 * (4 * Real.sqrt B ^ 2) := by ring
  have hbound : ∑ y, ((c y - c (y + t)) * (v y - v (y + t))) ^ 2 ≤ (8 * Real.sqrt B) ^ 2 := by
    rw [h8]
    linarith
  refine le_of_le_of_eq (Real.sqrt_le_sqrt hbound) (Real.sqrt_sq ?_)
  positivity

end Parisi.LocalChain.Proofs
