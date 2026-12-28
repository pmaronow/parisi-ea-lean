module
public import Parisi.SwapRemainder.Statements.Split

namespace Parisi.SwapRemainder.Proofs

private theorem srsplit_piece (A D r s : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : A ≤ D * (r + s)) :
    0 ≤ A * r / (r + s) ∧ A * r / (r + s) ≤ D * r ∧ A * r / (r + s) ≤ A := by
  rcases eq_or_lt_of_le (add_nonneg hr hs) with hz | hpos
  · have hA0 : A = 0 := by
      have h' := h
      rw [← hz, mul_zero] at h'
      exact le_antisymm h' hA
    have h0 : A * r / (r + s) = 0 := by
      rw [hA0, zero_mul, zero_div]
    rw [h0]
    exact ⟨le_refl 0, mul_nonneg hD hr, hA⟩
  · refine ⟨div_nonneg (mul_nonneg hA hr) hpos.le, ?_, ?_⟩
    · rw [div_le_iff₀ hpos]
      calc A * r ≤ D * (r + s) * r := mul_le_mul_of_nonneg_right h hr
        _ = D * r * (r + s) := by ring
    · rw [div_le_iff₀ hpos]
      calc A * r ≤ A * r + A * s := le_add_of_nonneg_right (mul_nonneg hA hs)
        _ = A * (r + s) := by ring

public theorem SRSplit : Parisi.SRSplitStatement := by
  intro X _ a p q D H hD hp hq ha hsum
  have key : ∀ z, 0 ≤ |a z| * p z / (p z + q z) ∧
      |a z| * p z / (p z + q z) ≤ D * p z ∧
      |a z| * p z / (p z + q z) ≤ |a z| ∧
      0 ≤ |a z| * q z / (p z + q z) ∧
      |a z| * q z / (p z + q z) ≤ D * q z ∧
      |a z| * q z / (p z + q z) ≤ |a z| := by
    intro z
    obtain ⟨h1, h2, h3⟩ :=
      srsplit_piece (|a z|) D (p z) (q z) (abs_nonneg _) hD (hp z) (hq z) (ha z)
    have hs : |a z| ≤ D * (q z + p z) := by
      rw [add_comm (q z) (p z)]
      exact ha z
    obtain ⟨h4, h5, h6⟩ :=
      srsplit_piece (|a z|) D (q z) (p z) (abs_nonneg _) hD (hq z) (hp z) hs
    rw [add_comm (q z) (p z)] at h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨fun z => |a z| * p z / (p z + q z), fun z => |a z| * q z / (p z + q z),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only
    rcases eq_or_lt_of_le (add_nonneg (hp z) (hq z)) with hz | hpos
    · have hA0 : |a z| = 0 := by
        have h' := ha z
        rw [← hz, mul_zero] at h'
        exact le_antisymm h' (abs_nonneg _)
      rw [← hz, div_zero, div_zero, add_zero]
      exact hA0
    · rw [← add_div, ← mul_add, mul_div_assoc, div_self hpos.ne', mul_one]
  · intro z
    exact (key z).1
  · intro z
    exact (key z).2.1
  · exact le_trans (Finset.sum_le_sum fun z _ => (key z).2.2.1) hsum
  · intro z
    exact (key z).2.2.2.1
  · intro z
    exact (key z).2.2.2.2.1
  · exact le_trans (Finset.sum_le_sum fun z _ => (key z).2.2.2.2.2) hsum

end Parisi.SwapRemainder.Proofs
