module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

private lemma dval_pos (d : Parisi.Dim) : (0:ℝ) < (d.val : ℝ) := by
  exact_mod_cast d.pos

private lemma pow_four_bound (m k v : ℕ) (hkv : k ≤ v) :
    4 * (k:ℝ) * (2:ℝ)^(4*m) ≤ (v:ℝ) * (2:ℝ)^(4*m+2) := by
  have hk : (k:ℝ) ≤ (v:ℝ) := by exact_mod_cast hkv
  have hp : (0:ℝ) ≤ (2:ℝ)^(4*m) := by positivity
  have h2 : (2:ℝ)^(4*m+2) = 4 * (2:ℝ)^(4*m) := by
    rw [pow_add]; norm_num; ring
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right hk hp]

public theorem csCost : Parisi.csCostStatement := by
  intro d L m k v hkv
  have hd : (0:ℝ) < (d.val : ℝ) := dval_pos d
  have hdne : (d.val : ℝ) ≠ 0 := ne_of_gt hd
  have hs : 0 ≤ Real.sqrt (Parisi.Spatial.rho d L) := Real.sqrt_nonneg _
  have hkey := pow_four_bound m k v hkv
  unfold Parisi.ColumnSwap.tailRate Parisi.ColumnSwap.dropRate
    Parisi.ColumnSwap.err Parisi.Spatial.shortSize
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hkey hd.le
  · have h := mul_le_mul_of_nonneg_right hkey hs
    calc 4 * (k:ℝ) * ((2:ℝ)^(4*m) * Real.sqrt (Parisi.Spatial.rho d L))
        = 4 * (k:ℝ) * (2:ℝ)^(4*m) * Real.sqrt (Parisi.Spatial.rho d L) := by ring
      _ ≤ (v:ℝ) * (2:ℝ)^(4*m+2) * Real.sqrt (Parisi.Spatial.rho d L) := h
  · have e : (d.val : ℝ) * (4 * (k:ℝ) * ((2:ℝ)^(4*m) / (d.val : ℝ)))
        = 4 * (k:ℝ) * (2:ℝ)^(4*m) := by
      field_simp
    rw [e]
    exact hkey

end Parisi.ColumnSwap.Proofs
