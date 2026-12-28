module
public import Parisi.Retention.Statements.Growth

namespace Parisi.Retention.Proofs

open Filter Topology

private lemma sq_eventually_gt_half (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ) < r n ^ 2 := by
  have h : Tendsto (fun n => r n ^ 2) atTop (𝓝 ((1 : ℝ) ^ 2)) := hr.pow 2
  rw [one_pow] at h
  exact h.eventually_const_lt (by norm_num)

private lemma mul_eventually_lt_half (m : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (m : ℝ) * b n < 1 / 2 := by
  have h : Tendsto (fun n => (m : ℝ) * b n) atTop (𝓝 ((m : ℝ) * 0)) := hb.const_mul _
  rw [mul_zero] at h
  exact h.eventually_lt_const (by norm_num)

public theorem retentionSizeCriterion : Parisi.retentionSizeCriterionStatement := by
  unfold Parisi.retentionSizeCriterionStatement
  intro N r b hr hb hrb
  rw [tendsto_atTop]
  intro m
  filter_upwards [sq_eventually_gt_half r hr, mul_eventually_lt_half m b hb] with n h1 h2
  by_contra hlt
  have hlt' : (N n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_le.mp hlt).le
  have hgt : (1 / 2 : ℝ) < (N n : ℝ) * b n := lt_of_lt_of_le h1 (hrb n)
  rcases le_or_gt (b n) 0 with hbn | hbn
  · have hnp : (N n : ℝ) * b n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hbn
    linarith
  · have hle : (N n : ℝ) * b n ≤ (m : ℝ) * b n := mul_le_mul_of_nonneg_right hlt' hbn.le
    linarith

end Parisi.Retention.Proofs
