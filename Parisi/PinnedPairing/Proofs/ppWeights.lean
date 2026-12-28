module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

open Parisi.Spatial

private theorem ppWeights_dval_pos (d : Dim) : (0 : ℝ) < ((d.val : ℕ) : ℝ) :=
  Nat.cast_pos.mpr d.pos

private theorem ppWeights_eta_bounds {d : Dim} {L : Side} (hS : SpectrumFacts d L) :
    0 ≤ eta d ∧ eta d ≤ 1 := by
  unfold SpectrumFacts at hS
  obtain ⟨⟨h1, h2⟩, -⟩ := hS
  have hpos : (0 : ℝ) < ((d.val : ℕ) : ℝ) := ppWeights_dval_pos d
  have h0 : (0 : ℝ) ≤ 1 / (2 * ((d.val : ℕ) : ℝ)) := by positivity
  constructor <;> linarith

private theorem ppWeights_wRow_bounds (d : Dim) :
    0 ≤ Real.rpow ((d.val : ℕ) : ℝ) ((-1 : ℝ) / 2) ∧
      Real.rpow ((d.val : ℕ) : ℝ) ((-1 : ℝ) / 2) ≤ 1 := by
  have hpos : (0 : ℝ) < ((d.val : ℕ) : ℝ) := ppWeights_dval_pos d
  have hone : (1 : ℝ) ≤ ((d.val : ℕ) : ℝ) := by
    exact_mod_cast d.pos
  refine ⟨Real.rpow_nonneg hpos.le _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hone (by norm_num)

public theorem ppWeights : Parisi.ppWeightsStatement := by
  intro d L hS j
  obtain ⟨he0, he1⟩ := ppWeights_eta_bounds hS
  obtain ⟨hr0, hr1⟩ := ppWeights_wRow_bounds d
  by_cases hj : j = 0
  · subst hj
    simp [w, wRow]
  · simp only [w, wRow, hj, ite_false]
    exact ⟨he0, he1, hr0, hr1⟩

end Parisi.PinnedPairing.Proofs
