module
public import Parisi.ShiftedFields.Statements.Variation

namespace Parisi.ShiftedFields.Proofs

open scoped ENNReal

private lemma sfHalfRoot_le_ofReal_sqrt (a d : ℝ≥0∞) (D : ℝ) (hD : 0 ≤ D)
    (ha : a ≤ (2⁻¹ * d) ^ (1 / 2 : ℝ)) (hd : d ≤ ENNReal.ofReal D) :
    a ≤ ENNReal.ofReal (Real.sqrt D) := by
  have h2 : (2⁻¹ : ℝ≥0∞) * d ≤ d :=
    mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.mpr one_le_two)
  have h3 : (2⁻¹ * d) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal D) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (h2.trans hd) (by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg hD (by norm_num), ← Real.sqrt_eq_rpow] at h3
  exact ha.trans h3

public theorem sfHalfRoot : Parisi.sfHalfRootStatement := by
  unfold Parisi.sfHalfRootStatement
  intro a d D hD ha hd
  have hle : a ≤ ENNReal.ofReal (Real.sqrt D) := sfHalfRoot_le_ofReal_sqrt a d D hD ha hd
  have hfin : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact ⟨hfin, ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg D) hle⟩

end Parisi.ShiftedFields.Proofs
