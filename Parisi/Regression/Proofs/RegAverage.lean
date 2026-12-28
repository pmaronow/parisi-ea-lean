module
public import Parisi.Regression.Statements.Bounds

@[expose] public section
noncomputable section
open Filter Topology

namespace Parisi.Regression.Proofs

private theorem mean_mono_aux {V : Type} [Fintype V] (u v : V → ℝ)
    (h : ∀ i, u i ≤ v i) : Parisi.mean u ≤ Parisi.mean v := by
  unfold Parisi.mean
  have hs : ∑ i, u i ≤ ∑ i, v i := Finset.sum_le_sum fun i _ => h i
  have hc : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right hs hc

private theorem mean_nonneg_aux {V : Type} [Fintype V] (u : V → ℝ)
    (h : ∀ i, 0 ≤ u i) : 0 ≤ Parisi.mean u := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

private theorem mean_add_aux {V : Type} [Fintype V] (u v : V → ℝ) :
    Parisi.mean (fun i => u i + v i) = Parisi.mean u + Parisi.mean v := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_const_mul_aux {V : Type} [Fintype V] (c : ℝ) (u : V → ℝ) :
    Parisi.mean (fun i => c * u i) = c * Parisi.mean u := by
  unfold Parisi.mean
  rw [← Finset.mul_sum, mul_div_assoc]

public theorem RegAverage : Parisi.RegAverageStatement := by
  intro D x y z f g a b c d hx hy hz hf0 hg0 hfg
  have hfbound : ∀ k, Parisi.mean (f k) ≤ Parisi.mean (x k) + a * Parisi.mean (z k) := by
    intro k
    calc Parisi.mean (f k)
        ≤ Parisi.mean (fun i => x k i + a * z k i) :=
          mean_mono_aux _ _ fun i => (hfg k i).1
      _ = Parisi.mean (x k) + a * Parisi.mean (z k) := by
          rw [mean_add_aux, mean_const_mul_aux]
  have hgbound : ∀ k, Parisi.mean (g k) ≤
      b * Parisi.mean (x k) + c * Parisi.mean (y k) + d * Parisi.mean (z k) := by
    intro k
    calc Parisi.mean (g k)
        ≤ Parisi.mean (fun i => b * x k i + c * y k i + d * z k i) :=
          mean_mono_aux _ _ fun i => (hfg k i).2
      _ = b * Parisi.mean (x k) + c * Parisi.mean (y k) + d * Parisi.mean (z k) := by
          rw [mean_add_aux, mean_add_aux, mean_const_mul_aux, mean_const_mul_aux,
            mean_const_mul_aux]
  have hlimF : Tendsto (fun k => Parisi.mean (x k) + a * Parisi.mean (z k)) atTop (𝓝 0) := by
    have h := hx.add (hz.const_mul a)
    rw [mul_zero, add_zero] at h
    exact h
  have hlimG : Tendsto
      (fun k => b * Parisi.mean (x k) + c * Parisi.mean (y k) + d * Parisi.mean (z k))
      atTop (𝓝 0) := by
    have h := ((hx.const_mul b).add (hy.const_mul c)).add (hz.const_mul d)
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
    exact h
  exact ⟨squeeze_zero (fun k => mean_nonneg_aux _ (hf0 k)) hfbound hlimF,
    squeeze_zero (fun k => mean_nonneg_aux _ (hg0 k)) hgbound hlimG⟩

end Parisi.Regression.Proofs
