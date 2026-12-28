module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private lemma cs_bilinear_cauchy {d : Dim} {L : Side} (u w : Vec d L) :
    (ip u w) ^ 2 ≤ sizeSq u * sizeSq w := by
  unfold ip sizeSq
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus d L)) u w

private lemma cs_bilinear_sizeSq_nonneg {d : Dim} {L : Side} (v : Vec d L) :
    0 ≤ sizeSq v := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg (v x)

private lemma cs_bilinear_sq {d : Dim} {L : Side} (M : Mat d L) (a : ℝ) (hM : OpBound M a)
    (u v : Vec d L) :
    (ip u (act M v)) ^ 2 ≤ (a * Real.sqrt (sizeSq u) * Real.sqrt (sizeSq v)) ^ 2 := by
  obtain ⟨_, hb⟩ := hM
  have h1 := cs_bilinear_cauchy u (act M v)
  have h2 : sizeSq u * sizeSq (act M v) ≤ sizeSq u * (a ^ 2 * sizeSq v) :=
    mul_le_mul_of_nonneg_left (hb v) (cs_bilinear_sizeSq_nonneg u)
  have hu : 0 ≤ sizeSq u := cs_bilinear_sizeSq_nonneg u
  have hv : 0 ≤ sizeSq v := cs_bilinear_sizeSq_nonneg v
  rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  calc (ip u (act M v)) ^ 2 ≤ sizeSq u * sizeSq (act M v) := h1
    _ ≤ sizeSq u * (a ^ 2 * sizeSq v) := h2
    _ = a ^ 2 * sizeSq u * sizeSq v := by ring

public theorem csBilinear : Parisi.csBilinearStatement := by
  intro d L M a hM u v
  have ha : 0 ≤ a := hM.1
  have hu : 0 ≤ sizeSq u := cs_bilinear_sizeSq_nonneg u
  have hv : 0 ≤ sizeSq v := cs_bilinear_sizeSq_nonneg v
  have hR : 0 ≤ a * Real.sqrt (sizeSq u) * Real.sqrt (sizeSq v) :=
    mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq (cs_bilinear_sq M a hM u v) hR

end Parisi.ColumnSwap.Proofs
