module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

private theorem sum_by_parts_weighted (a : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * (a (k + 1) - a k) =
      (m : ℝ) * a m - ∑ k ∈ Finset.range m, a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

public theorem auxPathTelescope : Parisi.auxPathTelescopeStatement := by
  unfold Parisi.auxPathTelescopeStatement
  intro n a J h1 h2
  have hr : (n : ℝ) + 1 ≠ 0 := by positivity

  have hTel : J 0 - J n = ∑ k ∈ Finset.range n, ((k : ℝ) + 1) / ((n : ℝ) + 1) * (a (k + 1) - a k) := by
    rw [← Finset.sum_range_sub' J n]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := h2 k (Finset.mem_range.mp hk)
    linarith

  have hDiv : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) / ((n : ℝ) + 1) * (a (k + 1) - a k) =
      (∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (a (k + 1) - a k)) / ((n : ℝ) + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [sum_by_parts_weighted a n] at hDiv
  rw [hDiv] at hTel
  have hJ0 : J 0 = 1 - a n + ((n : ℝ) * a n - ∑ k ∈ Finset.range n, a k) / ((n : ℝ) + 1) := by
    linarith [hTel, h1]
  rw [hJ0, Finset.sum_range_succ]
  field_simp
  ring

end Parisi.AuxPath.Proofs
