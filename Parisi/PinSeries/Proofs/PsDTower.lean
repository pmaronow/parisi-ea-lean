module
public import Parisi.PinSeries.Statements.Derivatives
public import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Parisi.PinSeries.Proofs

private theorem psD_iter_eq (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (h0 : g 0 = f)
    (hd : ∀ j : ℕ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      HasDerivWithinAt (g j) (g (j+1) θ) (Set.Icc 0 1) θ) :
    ∀ j : ℕ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      iteratedDerivWithin j f (Set.Icc 0 1) θ = g j θ := by
  intro j
  induction j with
  | zero =>
    intro θ _
    rw [iteratedDerivWithin_zero, h0]
  | succ n ih =>
    intro θ hθ
    have hEq : Set.EqOn (iteratedDerivWithin n f (Set.Icc 0 1)) (g n) (Set.Icc 0 1) :=
      fun x hx => ih x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (ih θ hθ)]
    exact (hd n θ hθ).derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)

private theorem psD_regular_of_iter (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (hd : ∀ j : ℕ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      HasDerivWithinAt (g j) (g (j+1) θ) (Set.Icc 0 1) θ)
    (hit : ∀ j : ℕ, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      iteratedDerivWithin j f (Set.Icc 0 1) θ = g j θ) :
    Parisi.psDRegular f := by
  unfold Parisi.psDRegular
  intro j θ hθ
  have h1 : HasDerivWithinAt (iteratedDerivWithin j f (Set.Icc 0 1))
      (g (j+1) θ) (Set.Icc 0 1) θ :=
    (hd j θ hθ).congr_of_mem (fun x hx => hit j x hx) hθ
  rw [hit (j+1) θ hθ]
  exact h1

public theorem PsDTower : Parisi.PsDTowerStatement := by
  intro f g h0 hd
  refine ⟨?_, psD_iter_eq f g h0 hd⟩
  exact psD_regular_of_iter f g hd (psD_iter_eq f g h0 hd)

end Parisi.PinSeries.Proofs
