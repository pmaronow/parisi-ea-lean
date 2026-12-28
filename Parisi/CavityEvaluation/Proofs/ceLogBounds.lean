module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

private theorem sub_one_le_sq_aux (u : ℝ) : u - 1 ≤ u ^ 2 := by
  nlinarith [sq_nonneg (u - 1), sq_nonneg u]

private theorem log_bounds_aux (h u b m : ℝ) (hu : 0 < u) (hm : m = 2 * Real.cosh h * u)
    (h2 : 2 ≤ m) (hb : u ^ 2 ≤ b) :
    0 ≤ Real.log m ∧ Real.log m ≤ Parisi.Cascade.terminal h + b := by
  have hcosh : 0 < 2 * Real.cosh h := by
    have := Real.cosh_pos h
    linarith
  have hlog : Real.log m = Real.log (2 * Real.cosh h) + Real.log u := by
    rw [hm, Real.log_mul hcosh.ne' hu.ne']
  have hnonneg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  refine ⟨hnonneg, ?_⟩
  unfold Parisi.Cascade.terminal
  rw [hlog]
  linarith [sub_one_le_sq_aux u]

public theorem ceLogBounds : Parisi.ceLogBoundsStatement := by
  unfold Parisi.ceLogBoundsStatement
  intro h u b m hu hm h2 hb1 hb2
  obtain ⟨hlog0, hlog1⟩ := log_bounds_aux h u b m hu hm h2 hb1
  unfold Parisi.ceControls
  exact ⟨hu, hm, hb1, hb2, hlog0, hlog1⟩

end Parisi.CavityEvaluation.Proofs
