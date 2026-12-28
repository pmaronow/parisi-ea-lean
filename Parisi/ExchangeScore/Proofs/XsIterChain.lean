module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open Set

private theorem continuousOn_of_xsClosed {f g : ℝ → ℝ} (h : Parisi.xsClosed f g) :
    ContinuousOn f (Icc 0 1) :=
  fun θ hθ => (h.2 θ hθ).continuousWithinAt

private theorem iteratedDerivWithin_eq_chain (f : ℝ → ℝ) (T : ℕ → ℝ → ℝ) (hT0 : T 0 = f)
    (hT : ∀ j, Parisi.xsClosed (T j) (T (j+1))) (j : ℕ) :
    ∀ θ ∈ Icc (0:ℝ) 1, iteratedDerivWithin j f (Icc 0 1) θ = T j θ := by
  induction j with
  | zero =>
    intro θ _
    rw [iteratedDerivWithin_zero, hT0]
  | succ j ih =>
    intro θ hθ
    have hEq : EqOn (iteratedDerivWithin j f (Icc 0 1)) (T j) (Icc 0 1) :=
      fun x hx => ih x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (ih θ hθ)]
    exact ((hT j).2 θ hθ).derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)

public theorem XsIterChain : Parisi.XsIterChainStatement := by
  intro f T hT0 hT j
  refine ⟨?_, iteratedDerivWithin_eq_chain f T hT0 hT j⟩
  cases j with
  | zero => exact continuousOn_of_xsClosed (hT 0)
  | succ j => exact (hT j).1

end Parisi.ExchangeScore.Proofs
