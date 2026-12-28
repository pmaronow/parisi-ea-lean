module
public import Parisi.ScheduleBounds.Statements.Iteration

namespace Parisi.ScheduleBounds.Proofs

private theorem sbUnroll_aux (K r : ℝ) (p : ℕ) (f : ℕ → ℝ) (hr : 0 ≤ r)
    (hf : ∀ j ∈ Finset.Icc 1 p, f j ≤ K + r * f (j+1)) :
    ∀ h, h ≤ p → f 1 ≤ K * (∑ i ∈ Finset.range h, r^i) + r^h * f (h+1) := by
  intro h
  induction h with
  | zero =>
    intro _
    simp
  | succ h ih =>
    intro hh
    have h1 := ih (by omega)
    have h2 := hf (h+1) (Finset.mem_Icc.mpr ⟨by omega, hh⟩)
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr h)
    have h4 : r^(h+1) = r^h * r := pow_succ r h
    have h5 : r^h * (K + r * f (h+1+1)) = r^h * K + r^(h+1) * f (h+1+1) := by
      rw [h4]; ring
    rw [Finset.sum_range_succ]
    linarith [h1, h3, h5]

public theorem sbUnroll : Parisi.sbUnrollStatement := by
  unfold Parisi.sbUnrollStatement
  intro K r p f hr hf h hh
  exact sbUnroll_aux K r p f hr hf h hh

end Parisi.ScheduleBounds.Proofs
