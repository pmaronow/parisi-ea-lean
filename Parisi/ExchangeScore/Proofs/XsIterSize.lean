module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

private lemma abs_prod_le_pow (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (j : ℕ)
    (h : ∀ k ∈ Finset.range j, |f k| ≤ c) :
    |∏ k ∈ Finset.range j, f k| ≤ c ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, abs_mul, pow_succ]
    have hm : |∏ k ∈ Finset.range m, f k| ≤ c ^ m :=
      ih (fun k hk => h k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)))
    exact mul_le_mul hm (h m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      (abs_nonneg _) (pow_nonneg hc m)

private lemma score_label_le (n j k : ℕ) (hk : k ∈ Finset.range j) :
    8 * ((n + 2 * k : ℕ) : ℝ) ^ 2 ≤ 8 * ((n + 2 * j : ℕ) : ℝ) ^ 2 := by
  have hkj : k < j := Finset.mem_range.mp hk
  have hle : ((n + 2 * k : ℕ) : ℝ) ≤ ((n + 2 * j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 2 * k ≤ n + 2 * j)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) (by norm_num)

public theorem XsIterSize : Parisi.XsIterSizeStatement := by
  unfold Parisi.XsIterSizeStatement
  intro d L x s hs n j U σ
  simp only [Parisi.xsIter]
  rw [abs_mul]
  have hb : ∀ k ∈ Finset.range j,
      |Parisi.Spatial.score (n + 2 * k) x s σ| ≤ 8 * ((n + 2 * j : ℕ) : ℝ) ^ 2 := by
    intro k hk
    exact (hs (n + 2 * k) σ).trans (score_label_le n j k hk)
  have hP := abs_prod_le_pow (fun k => Parisi.Spatial.score (n + 2 * k) x s σ)
    (8 * ((n + 2 * j : ℕ) : ℝ) ^ 2) (by positivity) j hb
  calc |U σ| * |∏ k ∈ Finset.range j, Parisi.Spatial.score (n + 2 * k) x s σ|
      ≤ |U σ| * (8 * ((n + 2 * j : ℕ) : ℝ) ^ 2) ^ j :=
        mul_le_mul_of_nonneg_left hP (abs_nonneg _)
    _ = (8:ℝ) ^ j * ((n + 2 * j : ℕ) : ℝ) ^ (2 * j) * |U σ| := by
        rw [mul_pow, ← pow_mul]
        ring

end Parisi.ExchangeScore.Proofs
