module
public import Parisi.AuxLevel.Statements.Observables

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem edge_coord_bound (p : Parameters) (d : Dim) (L : Side)
    (hp : pathFacts p d L) (k : ℕ) (hk : k ≤ depth d) (z : ALInput d L)
    (x : Torus d L) : |levelGradient p z k x| ≤ 1 := by
  unfold pathFacts at hp
  exact ((hp.2.1 k hk z).2.1) x

private theorem edge_term_le (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a - b) ^ 2 ≤ 4 := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have h : (a - b) ^ 2 ≤ 2 ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  calc (a - b) ^ 2 ≤ 2 ^ 2 := h
    _ = 4 := by norm_num

private theorem edge_sizeSq_le (p : Parameters) (d : Dim) (L : Side)
    (hp : pathFacts p d L) (j : ℕ) (hj : j < depth d) (z : ALInput d L) :
    sizeSq (levelGradient p z (j+1) - levelGradient p z j) ≤ 4 * alN d L := by
  unfold sizeSq alN
  have hsum : ∑ x : Torus d L, (levelGradient p z (j+1) - levelGradient p z j) x ^ 2
      ≤ ∑ _x : Torus d L, (4 : ℝ) :=
    Finset.sum_le_sum (fun x _ =>
      edge_term_le _ _
        (edge_coord_bound p d L hp (j+1) (Nat.succ_le_of_lt hj) z x)
        (edge_coord_bound p d L hp j (Nat.le_of_lt hj) z x))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

private theorem edge_meas (p : Parameters) (d : Dim) (L : Side)
    (hR : alRegular p d L) (j : ℕ) (hj : j < depth d) (i : Torus d L) :
    Measurable (fun z : ALInput d L =>
      (levelGradient p z (j+1) - levelGradient p z j) i) := by
  unfold alRegular at hR
  exact (hR.2.1 (j+1) (Nat.succ_le_of_lt hj) i).sub (hR.2.1 j (Nat.le_of_lt hj) i)

private theorem edge_alN_nonneg (d : Dim) (L : Side) : 0 ≤ alN d L := by
  unfold alN
  positivity

private theorem edge_one_le {d : Dim} {L : Side} (z : ALInput d L) :
    (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by
  nlinarith [norm_nonneg z]

public theorem ALEdgeVec : Parisi.ALEdgeVecStatement := by
  intro p d L hp hR j hj
  unfold alVecBound
  refine ⟨fun i => edge_meas p d L hR j hj i, 4 * alN d L + 1, ?_, ?_⟩
  · linarith [edge_alN_nonneg d L]
  · intro z
    have h1 := edge_sizeSq_le p d L hp j hj z
    have h2 := edge_one_le (d := d) (L := L) z
    have hN := edge_alN_nonneg d L
    calc sizeSq (levelGradient p z (j+1) - levelGradient p z j)
        ≤ 4 * alN d L := h1
      _ ≤ (4 * alN d L + 1) * 1 := by linarith
      _ ≤ (4 * alN d L + 1) * (1 + ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by linarith)

end Parisi.AuxLevel.Proofs
