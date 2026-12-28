module
public import Parisi.Scales.Statements.Whole

namespace Parisi.Scales.Proofs

private lemma natBound_of_half {d L m : ℕ} (hm : m ≤ d * (L / 2)) : m ≤ d * L :=
  le_trans hm (Nat.mul_le_mul le_rfl (Nat.div_le_self _ _))

public theorem scalesDistanceCast : Parisi.scalesDistanceCastStatement := by
  intro d L m r hm hr
  have h1 : m ≤ d.val * L.val := natBound_of_half hm
  have h2 : (m : ℝ) ≤ ((d.val * L.val : ℕ) : ℝ) := Nat.cast_le.mpr h1
  have h3 : (L.val : ℝ) ≤ ((⌈r⌉₊ : ℕ) : ℝ) := hr.trans (Nat.le_ceil r)
  have h4 : (d.val : ℝ) * (L.val : ℝ) ≤ (d.val : ℝ) * ((⌈r⌉₊ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  calc (m : ℝ) ≤ ((d.val * L.val : ℕ) : ℝ) := h2
    _ = (d.val : ℝ) * (L.val : ℝ) := by push_cast; ring
    _ ≤ (d.val : ℝ) * ((⌈r⌉₊ : ℕ) : ℝ) := h4

end Parisi.Scales.Proofs
