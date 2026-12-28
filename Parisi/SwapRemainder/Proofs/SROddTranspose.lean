module
public import Parisi.SwapRemainder.Statements.OddTools

namespace Parisi.SwapRemainder.Proofs

private lemma sr_quad_identity {d : Dim} {L : Side} (M : Parisi.Spatial.Mat d L)
    (v u : Parisi.Spatial.Vec d L) (hu : ∀ x, u x = ∑ y, M y x * v y) :
    Parisi.Spatial.sizeSq u = ∑ y, v y * Parisi.Spatial.act M u y := by
  have key : ∀ x, u x ^ 2 = ∑ y, v y * (M y x * u x) := by
    intro x
    calc u x ^ 2 = u x * ∑ y, M y x * v y := by rw [sq, ← hu x]
      _ = ∑ y, u x * (M y x * v y) := by rw [Finset.mul_sum]
      _ = ∑ y, v y * (M y x * u x) := Finset.sum_congr rfl fun y _ => by ring
  unfold Parisi.Spatial.sizeSq
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Parisi.Spatial.act, Finset.mul_sum]

private lemma sr_core {d : Dim} {L : Side} (M : Parisi.Spatial.Mat d L) (a : ℝ)
    (hb : ∀ w : Parisi.Spatial.Vec d L,
      Parisi.Spatial.sizeSq (Parisi.Spatial.act M w) ≤ a ^ 2 * Parisi.Spatial.sizeSq w)
    (v u : Parisi.Spatial.Vec d L) (hu : ∀ x, u x = ∑ y, M y x * v y) :
    Parisi.Spatial.sizeSq u ≤ a ^ 2 * Parisi.Spatial.sizeSq v := by
  have hv0 : 0 ≤ Parisi.Spatial.sizeSq v := by
    unfold Parisi.Spatial.sizeSq
    exact Finset.sum_nonneg fun y _ => sq_nonneg _
  have hu0 : 0 ≤ Parisi.Spatial.sizeSq u := by
    unfold Parisi.Spatial.sizeSq
    exact Finset.sum_nonneg fun y _ => sq_nonneg _
  have hQ := sr_quad_identity M v u hu
  have h1 : (∑ y, v y * Parisi.Spatial.act M u y) ^ 2 ≤
      Parisi.Spatial.sizeSq v * Parisi.Spatial.sizeSq (Parisi.Spatial.act M u) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Parisi.Spatial.act M u)
  have h2 : Parisi.Spatial.sizeSq v * Parisi.Spatial.sizeSq (Parisi.Spatial.act M u) ≤
      Parisi.Spatial.sizeSq v * (a ^ 2 * Parisi.Spatial.sizeSq u) :=
    mul_le_mul_of_nonneg_left (hb u) hv0
  have e : Parisi.Spatial.sizeSq u * Parisi.Spatial.sizeSq u =
      (∑ y, v y * Parisi.Spatial.act M u y) ^ 2 := by
    rw [hQ]
    ring
  have hmain : Parisi.Spatial.sizeSq u * Parisi.Spatial.sizeSq u ≤
      (a ^ 2 * Parisi.Spatial.sizeSq v) * Parisi.Spatial.sizeSq u := by
    nlinarith [e, h1, h2]
  rcases hu0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg a) hv0
  · nlinarith [hmain, hpos]

public theorem SROddTranspose : Parisi.SROddTransposeStatement := by
  unfold Parisi.SROddTransposeStatement
  intro d L M a hM
  unfold Parisi.Spatial.OpBound at hM ⊢
  obtain ⟨ha, hb⟩ := hM
  exact ⟨ha, fun v => sr_core M a hb v (Parisi.Spatial.act (Parisi.sRTranspose M) v)
    (fun x => rfl)⟩

end Parisi.SwapRemainder.Proofs
