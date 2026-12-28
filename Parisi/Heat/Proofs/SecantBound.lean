module
public import Parisi.Heat.Statements.Product
public import Mathlib.Analysis.Calculus.MeanValue

namespace Parisi.Heat.Proofs

private lemma half_norm_le_of_abs_le {G : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) {u : ℝ}
    (h : |G u| ≤ b) : ‖G u / 2‖ ≤ b := by
  have h2 : |G u / 2| = |G u| / 2 := by
    rw [abs_div]
    norm_num
  rw [Real.norm_eq_abs, h2]
  linarith [abs_nonneg (G u)]

public theorem SecantBound : Parisi.Heat.SecantBoundStatement := by
  unfold Parisi.Heat.SecantBoundStatement
  intro F G a b ha hF hG u hu
  have haS : a ∈ Set.Icc (0 : ℝ) (a + 1) := ⟨ha, by linarith⟩
  have hb : 0 ≤ b := le_trans (abs_nonneg _) (hG a haS)
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) (a + 1),
      HasDerivWithinAt F ((fun v => G v / 2) x) (Set.Icc (0 : ℝ) (a + 1)) x := by
    intro x hx
    exact (hF x hx.1).mono Set.Icc_subset_Ici_self
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) (a + 1), ‖(fun v => G v / 2) x‖ ≤ b := by
    intro x hx
    exact half_norm_le_of_abs_le hb (hG x hx)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F)
    (f' := fun v => G v / 2) (C := b) hf hbound (convex_Icc 0 (a + 1)) haS hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  exact key

end Parisi.Heat.Proofs
