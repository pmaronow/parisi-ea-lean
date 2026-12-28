module
public import Parisi.Brascamp.Statements.Limit

namespace Parisi.Brascamp.Proofs

private theorem bl_dual_expand {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) :
    x = ∑ i, x i • (Pi.single i (1 : ℝ) : I → ℝ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem bl_dual_apply {I : Type} [Fintype I] [DecidableEq I]
    (B : (I → ℝ) →L[ℝ] ℝ) (w : I → ℝ) (hw : ∀ j, w j = B (Pi.single j 1)) :
    B w = Parisi.Local.sqNorm w := by
  have h : w = ∑ i, w i • (Pi.single i (1 : ℝ) : I → ℝ) := bl_dual_expand w
  calc B w = B (∑ i, w i • (Pi.single i (1 : ℝ) : I → ℝ)) := by rw [← h]
    _ = ∑ i, w i * B (Pi.single i 1) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = ∑ i, w i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hw i]
      ring
    _ = Parisi.Local.sqNorm w := rfl

public theorem blDual : Parisi.blDualStatement := by
  unfold Parisi.blDualStatement
  intro I _ _ L B hB
  obtain ⟨w, hw⟩ : ∃ w : I → ℝ, ∀ j, w j = B (Pi.single j 1) := ⟨_, fun j => rfl⟩
  have hBw : B w = Parisi.Local.sqNorm w := bl_dual_apply B w hw
  have hsum : (∑ i, (B (Pi.single i 1)) ^ 2) = Parisi.Local.sqNorm w := by
    show _ = ∑ i, w i ^ 2
    apply Finset.sum_congr rfl
    intro i _
    rw [hw i]
  rw [hsum]
  have hkey : (B w) ^ 2 ≤ L ^ 2 * Parisi.Local.sqNorm w := hB w
  rw [hBw] at hkey
  rcases lt_or_ge 0 (Parisi.Local.sqNorm w) with hpos | hnonpos
  · have h2 : Parisi.Local.sqNorm w * Parisi.Local.sqNorm w
        ≤ L ^ 2 * Parisi.Local.sqNorm w := by
      calc Parisi.Local.sqNorm w * Parisi.Local.sqNorm w
          = Parisi.Local.sqNorm w ^ 2 := (sq _).symm
        _ ≤ L ^ 2 * Parisi.Local.sqNorm w := hkey
    exact le_of_mul_le_mul_right h2 hpos
  · exact le_trans hnonpos (sq_nonneg L)

end Parisi.Brascamp.Proofs
