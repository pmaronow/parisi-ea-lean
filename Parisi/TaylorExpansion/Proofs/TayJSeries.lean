module
public import Parisi.TaylorExpansion.Statements.Jets
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Parisi.TaylorExpansion.Proofs

private theorem tayJJet_hasSum (m : ℕ) (b : ℕ → ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (h : ∀ j : ℕ, HasSum (fun k => b k * iteratedDerivWithin j (g k) (Set.Icc 0 1) 0)
      (iteratedDerivWithin j f (Set.Icc 0 1) 0)) :
    HasSum (fun k => b k * Parisi.tayJJet m (g k)) (Parisi.tayJJet m f) := by
  unfold Parisi.tayJJet
  have hs : ∀ j ∈ Finset.range (2 * m),
      HasSum (fun k => b k * iteratedDerivWithin j (g k) (Set.Icc 0 1) 0 / (j.factorial : ℝ))
        (iteratedDerivWithin j f (Set.Icc 0 1) 0 / (j.factorial : ℝ)) :=
    fun j _ => (h j).div_const _
  have H := hasSum_sum hs
  simpa only [Finset.mul_sum, mul_div_assoc] using H

public theorem TayJSeries : Parisi.TayJSeriesStatement := by
  intro m b f g h1 h2
  have hJ := tayJJet_hasSum m b f g h2
  have key : (fun k => b k * (g k 1 - Parisi.tayJJet m (g k)))
      = fun k => b k * g k 1 - b k * Parisi.tayJJet m (g k) := by
    funext k
    rw [mul_sub]
  rw [key]
  exact h1.sub hJ

end Parisi.TaylorExpansion.Proofs
