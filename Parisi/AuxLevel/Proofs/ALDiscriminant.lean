module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

private lemma discr_core (N ρ B E V : ℝ) (hN : 0 < N) (hBN : B ≤ N) (hV : V ≤ 2 * N * ρ)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * B + (2 * t) * E + 1 * V) : E ^ 2 ≤ 2 * N ^ 2 * ρ := by
  have hN0 : N ≠ 0 := ne_of_gt hN
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -E / N := ⟨_, rfl⟩
  have hEt : E = -t * N := by
    rw [ht]
    field_simp
  have h1 := h t
  rw [hEt] at h1
  have h2 : t ^ 2 * B ≤ t ^ 2 * N := mul_le_mul_of_nonneg_left hBN (sq_nonneg t)
  have h3 : t ^ 2 * N ≤ V := by linarith
  have h4 : N * (t ^ 2 * N) ≤ N * V := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 : E ^ 2 = t ^ 2 * N * N := by
    rw [hEt]
    ring
  have h6 : N * V ≤ N * (2 * N * ρ) := mul_le_mul_of_nonneg_left hV hN.le
  rw [h5]
  linarith

public theorem ALDiscriminant : Parisi.ALDiscriminantStatement := by
  unfold Parisi.ALDiscriminantStatement
  intro N ρ B E V hN hBN hV h
  exact discr_core N ρ B E V hN hBN hV h

end Parisi.AuxLevel.Proofs
