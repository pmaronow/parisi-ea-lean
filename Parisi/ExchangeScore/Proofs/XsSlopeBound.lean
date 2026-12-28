module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open Set

private theorem slope_of_bound (f g : ℝ → ℝ) (M : ℝ)
    (hd : ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g θ) (Icc 0 1) θ)
    (hg : ∀ θ, |g θ| ≤ M) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f y - f x| ≤ M * |y - x| := by
  have hbound : ∀ θ ∈ Icc (0:ℝ) 1, ‖g θ‖ ≤ M := by
    intro θ _
    rw [Real.norm_eq_abs]
    exact hg θ
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (s := Icc (0:ℝ) 1) (C := M) hd hbound (convex_Icc 0 1) hx hy
  simpa only [Real.norm_eq_abs] using key

public theorem XsSlopeBound : Parisi.XsSlopeBoundStatement := by
  intro d L F G M hFG hG τ x hx y hy
  rcases hFG τ with ⟨_, hd⟩
  exact slope_of_bound (F τ) (G τ) M hd (fun θ => hG τ θ) x y hx hy

end Parisi.ExchangeScore.Proofs
