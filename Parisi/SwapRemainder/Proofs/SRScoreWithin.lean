module
public import Parisi.SwapRemainder.Statements.Score
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Parisi.SwapRemainder.Proofs

open Set

private theorem within_jet_eq (F : ℕ → ℝ → ℝ)
    (h : ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F j) (F (j+1) θ) (Icc 0 1) θ) :
    ∀ j : ℕ, EqOn (iteratedDerivWithin j (F 0) (Icc 0 1)) (F j) (Icc 0 1) := by
  intro j
  induction j with
  | zero =>
    intro θ _
    rw [iteratedDerivWithin_zero]
  | succ j ih =>
    intro θ hθ
    rw [iteratedDerivWithin_succ]
    have hd : HasDerivWithinAt (iteratedDerivWithin j (F 0) (Icc 0 1)) (F (j+1) θ) (Icc 0 1) θ :=
      (h j θ hθ).congr_of_mem (fun x hx => ih hx) hθ
    exact hd.derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)

private theorem within_contDiff (F : ℕ → ℝ → ℝ)
    (h : ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F j) (F (j+1) θ) (Icc 0 1) θ)
    (n : ℕ) : ContDiffOn ℝ n (F 0) (Icc 0 1) := by
  have hj := within_jet_eq F h
  refine (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_Icc_zero_one).2 ⟨?_, ?_⟩
  · intro m _
    have hc : ContinuousOn (F m) (Icc 0 1) := fun θ hθ => (h m θ hθ).continuousWithinAt
    exact hc.congr (hj m)
  · intro m _
    have hc : DifferentiableOn ℝ (F m) (Icc 0 1) := fun θ hθ => (h m θ hθ).differentiableWithinAt
    exact hc.congr (fun x hx => hj m hx)

public theorem SRScoreWithin : Parisi.SRScoreWithinStatement := by
  unfold Parisi.SRScoreWithinStatement
  intro F h
  exact ⟨fun j => within_contDiff F h j, within_jet_eq F h⟩

end Parisi.SwapRemainder.Proofs
