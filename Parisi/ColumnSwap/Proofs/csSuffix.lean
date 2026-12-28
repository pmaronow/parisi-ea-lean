module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem csSuffix_pow_le (k j : ℕ) (h : k ≤ j) :
    (2:ℝ) ^ k ≤ (2:ℝ) ^ j :=
  pow_le_pow_right₀ (by norm_num) h

private theorem csSuffix_tail_le (k j : ℕ) (d : ℕ) (h : k ≤ j) :
    (2:ℝ) ^ k / (d : ℝ) ≤ (2:ℝ) ^ j / (d : ℝ) := by
  have hp : (2:ℝ) ^ k ≤ (2:ℝ) ^ j := csSuffix_pow_le k j h
  gcongr

private theorem csSuffix_drop_le (k j : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : k ≤ j) :
    (2:ℝ) ^ k * x ≤ (2:ℝ) ^ j * x := by
  have hp : (2:ℝ) ^ k ≤ (2:ℝ) ^ j := csSuffix_pow_le k j h
  gcongr

public theorem csSuffix : Parisi.csSuffixStatement := by
  intro d L hF Q r n R j hQ hpos hlen b s σ z y
  unfold chainFacts at hF
  obtain ⟨_, hM⟩ := hF
  obtain ⟨_, _, hPos⟩ := hM Q r n R hQ
  obtain ⟨hEst, _⟩ := hPos hpos
  obtain ⟨hDiff, hAbs⟩ := hEst (turn b s y σ) z y
  constructor
  · exact le_trans hAbs (csSuffix_tail_le (len Q) j d.val hlen)
  · exact le_trans hDiff (csSuffix_drop_le (len Q) j (Real.sqrt (rho d L))
      (Real.sqrt_nonneg _) hlen)

end Parisi.ColumnSwap.Proofs
