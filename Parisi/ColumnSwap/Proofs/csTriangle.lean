module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem cs_sizeSq_nonneg (v : Vec d L) : 0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private theorem cs_sizeSq_add (u v : Vec d L) :
    sizeSq (u + v) = sizeSq u + sizeSq v + 2 * ∑ x, u x * v x := by
  unfold sizeSq
  simp only [Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem cs_sizeSq_sub (u v : Vec d L) :
    sizeSq (u - v) = sizeSq u + sizeSq v - 2 * ∑ x, u x * v x := by
  unfold sizeSq
  simp only [Pi.sub_apply]
  have h : ∑ x, (u x - v x) ^ 2 = ∑ x, (u x ^ 2 + v x ^ 2 - 2 * (u x * v x)) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private theorem cs_cross_sq_le (u v : Vec d L) :
    (∑ x, u x * v x) ^ 2 ≤ sizeSq u * sizeSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

public theorem csTriangle : Parisi.csTriangleStatement := by
  unfold Parisi.csTriangleStatement
  intro d L u v a b t ha hb ht hu hv
  have hUnn : 0 ≤ sizeSq u := cs_sizeSq_nonneg u
  have hVnn : 0 ≤ sizeSq v := cs_sizeSq_nonneg v
  have hat : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg a) ht
  have hbt : 0 ≤ b ^ 2 * t := mul_nonneg (sq_nonneg b) ht
  have habt : 0 ≤ a * b * t := mul_nonneg (mul_nonneg ha hb) ht
  have hUV : sizeSq u * sizeSq v ≤ (a * b * t) ^ 2 := by
    calc sizeSq u * sizeSq v ≤ (a ^ 2 * t) * (b ^ 2 * t) :=
          mul_le_mul hu hv hVnn hat
      _ = (a * b * t) ^ 2 := by ring
  have hP : (∑ x, u x * v x) ^ 2 ≤ (a * b * t) ^ 2 :=
    le_trans (cs_cross_sq_le u v) hUV
  have hP1 : ∑ x, u x * v x ≤ a * b * t := by nlinarith [hP, habt]
  have hP2 : -(∑ x, u x * v x) ≤ a * b * t := by nlinarith [hP, habt]
  have expand : (a + b) ^ 2 * t = a ^ 2 * t + b ^ 2 * t + 2 * (a * b * t) := by ring
  constructor
  · rw [cs_sizeSq_add, expand]
    linarith
  · rw [cs_sizeSq_sub, expand]
    linarith

end Parisi.ColumnSwap.Proofs
