module
public import Parisi.OddIteration.Statements.Free

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma oi_dim_one_le (d : Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  have h1 : 1 ≤ d.val := d.pos
  exact_mod_cast h1

private lemma oi_dim_rpow_pos (d : Dim) (s : ℝ) : 0 < Real.rpow (d.val : ℝ) s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (oi_dim_one_le d)) s

private lemma oi_inv_dim_le_one (d : Dim) : 1 / (d.val : ℝ) ≤ 1 := by
  rw [div_le_one (lt_of_lt_of_le one_pos (oi_dim_one_le d))]
  exact oi_dim_one_le d

public theorem OiSigns : Parisi.oiSignsStatement := by
  unfold Parisi.oiSignsStatement
  intro p d L hs
  obtain ⟨hs1, hs2, _, _⟩ := hs
  have hinv0 : 0 ≤ 1 / (d.val : ℝ) := by positivity
  have hinv1 : 1 / (d.val : ℝ) ≤ 1 := oi_inv_dim_le_one d
  refine ⟨?_, ?_, ?_⟩
  ·
    exact le_trans hinv0 (le_trans hs1 hs2)
  · intro h
    unfold Parisi.oiDiscount
    exact ⟨by positivity, pow_le_one₀ hinv0 hinv1⟩
  · intro i m
    have hsq : 0 ≤ Real.sqrt (rowMoment p i m (unit d L)) := Real.sqrt_nonneg _
    unfold Parisi.Spatial.hMoment
    exact ⟨le_add_of_nonneg_right hsq,
      add_nonneg (oi_dim_rpow_pos d _).le hsq⟩

end Parisi.OddIteration.Proofs
