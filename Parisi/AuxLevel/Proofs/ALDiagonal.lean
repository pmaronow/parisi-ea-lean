module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma sizeSq_eq_ip_self {d : Dim} {L : Side} (v : Vec d L) :
    sizeSq v = ip v v := by
  unfold sizeSq ip
  exact Finset.sum_congr rfl (fun x _ => sq (v x))

private lemma alSquare_eq_alCross_self (p : Parameters) (d : Dim) (L : Side) (k : ℕ) :
    alSquare (d := d) (L := L) p k = alCross (d := d) (L := L) p k k := by
  funext z σ
  exact sizeSq_eq_ip_self _

private lemma alA_eq_of_isolated (p : Parameters) (d : Dim) (L : Side) (k : ℕ)
    (hiso : isolatedLevel p d L) (hk : k ∈ Finset.Icc 1 (depth d)) :
    alA p d L k = alB p d L k / (levels d : ℝ) + alE p d L k k / Real.sqrt (delta d) := by
  have hI := hiso k hk k (Or.inr rfl)
  simp only [↓reduceIte] at hI
  unfold alA alB alE
  rw [alSquare_eq_alCross_self]
  exact hI

private lemma levels_mul_div_cancel (d : Dim) (b : ℝ) :
    (levels d : ℝ) * (b / (levels d : ℝ)) = b := by
  have hr : (levels d : ℝ) ≠ 0 := by
    have : (0:ℝ) < (levels d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (depth d))
    exact ne_of_gt this
  field_simp

public theorem ALDiagonal : Parisi.ALDiagonalStatement := by
  intro p d L hiso herr htrace k hk
  have hkd : k ≤ depth d := (Finset.mem_Icc.mp hk).2
  have hA := alA_eq_of_isolated p d L k hiso hk
  have hdiv := levels_mul_div_cancel d (alB p d L k)
  have hS : alS p d L k ≤ (levels d : ℝ) * alA p d L k := htrace k hkd
  rw [hA] at hS
  have hsplit : (levels d : ℝ) * (alB p d L k / (levels d : ℝ) +
      alE p d L k k / Real.sqrt (delta d)) =
      alB p d L k + (levels d : ℝ) * (alE p d L k k / Real.sqrt (delta d)) := by
    rw [mul_add, hdiv]
  have hE := herr k hk k hkd
  obtain ⟨_, hE2⟩ := abs_le.mp hE
  rw [hsplit] at hS
  linarith

end Parisi.AuxLevel.Proofs
