module
public import Parisi.TaylorExpansion.Statements.Jets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Parisi.TaylorExpansion.Proofs

open Set

private theorem iteratedDerivWithin_succ_scaled_at_zero {f h : ℝ → ℝ} (c : ℝ) (j : ℕ)
    (hd : ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (c * h θ) (Icc (0:ℝ) 1) θ) :
    iteratedDerivWithin (j+1) f (Icc (0:ℝ) 1) 0 =
      c * iteratedDerivWithin j h (Icc (0:ℝ) 1) 0 := by
  have hEq : Set.EqOn (derivWithin f (Icc (0:ℝ) 1)) (fun θ => c * h θ) (Icc (0:ℝ) 1) := by
    intro θ hθ
    exact (hd θ hθ).derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)
  rw [iteratedDerivWithin_succ']
  calc iteratedDerivWithin j (derivWithin f (Icc (0:ℝ) 1)) (Icc (0:ℝ) 1) 0
      = iteratedDerivWithin j (fun θ => c * h θ) (Icc (0:ℝ) 1) 0 :=
        iteratedDerivWithin_congr hEq (Set.left_mem_Icc.mpr zero_le_one)
    _ = c * iteratedDerivWithin j h (Icc (0:ℝ) 1) 0 :=
        iteratedDerivWithin_const_mul_field c h

public theorem TayJDerivStep : Parisi.TayJDerivStepStatement := by
  intro p d L c hs i B x s hs0 n U hn hU j
  exact iteratedDerivWithin_succ_scaled_at_zero p.t j ((hs i B x s hs0).1 n U hn hU).2.1

end Parisi.TaylorExpansion.Proofs
