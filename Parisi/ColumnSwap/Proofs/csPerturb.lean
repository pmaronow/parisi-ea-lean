module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

theorem csp_sizeSq_nonneg {d : Dim} {L : Side} (w : Vec d L) : 0 ≤ sizeSq w := by
  unfold sizeSq
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

theorem csp_act_sub {d : Dim} {L : Side} (M H : Mat d L) (w : Vec d L) :
    act H w = act M w - act (M - H) w := by
  funext x
  show ∑ y, H x y * w y = (∑ y, M x y * w y) - ∑ y, (M x y - H x y) * w y
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem csp_row_sub {d : Dim} {L : Side} (M H : Mat d L) (x : Torus d L) :
    H x = M x - (M - H) x := by
  funext y
  show H x y = M x y - (M x y - H x y)
  ring

public theorem csPerturb : Parisi.csPerturbStatement := by
  unfold Parisi.csPerturbStatement
  intro htri hrow d L M H a b t u v hM hR hMH hau hbv
  obtain ⟨ha, hOpM⟩ := hM
  obtain ⟨hb, hRowM⟩ := hR
  obtain ⟨ht, hOpMH⟩ := hMH
  have hRowMH : RowBound (M - H) t := hrow (M - H) t ⟨ht, hOpMH⟩
  have hOp : OpBound H u := by
    refine ⟨by linarith, fun w => ?_⟩
    have hT := (htri (d := d) (L := L) (act M w) (act (M - H) w) a t (sizeSq w)
      ha ht (csp_sizeSq_nonneg w) (hOpM w) (hOpMH w)).2
    rw [csp_act_sub M H w]
    have hpow : (a + t) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmul : (a + t) ^ 2 * sizeSq w ≤ u ^ 2 * sizeSq w :=
      mul_le_mul_of_nonneg_right hpow (csp_sizeSq_nonneg w)
    exact le_trans hT hmul
  have hRow : RowBound H v := by
    refine ⟨by linarith, fun x => ?_⟩
    have h1 : sizeSq (M x) ≤ b ^ 2 * 1 := by rw [mul_one]; exact hRowM x
    have h2 : sizeSq ((M - H) x) ≤ t ^ 2 * 1 := by rw [mul_one]; exact hRowMH.2 x
    have hT := (htri (d := d) (L := L) (M x) ((M - H) x) b t 1
      hb ht zero_le_one h1 h2).2
    have hpow : (b + t) ^ 2 * 1 ≤ v ^ 2 := by
      rw [mul_one]
      exact pow_le_pow_left₀ (by linarith) hbv 2
    rw [csp_row_sub M H x]
    linarith
  exact ⟨hOp, hRow⟩

end Parisi.ColumnSwap.Proofs
