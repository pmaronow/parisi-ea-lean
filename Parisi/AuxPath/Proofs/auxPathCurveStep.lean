module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial

public theorem auxPathCurveStep : Parisi.auxPathCurveStepStatement := by
  unfold Parisi.auxPathCurveStepStatement
  intro hNorm hStep hPos hTail hMeas hDeriv hFam hTilt d L hA H s j hj hG x F b hF
  dsimp only
  have hTl := hTail hPos d L H s x j F b hF
  have hSt := hStep hNorm d L hA H s j hj x
  have hFm := hFam hMeas hDeriv d L H s j hG x F b hF hTl.1 hSt.1 hSt.2.1 hSt.2.2.1
  obtain ⟨-, hJ⟩ := hTilt _ _ _ _ _ _ _ _ hFm

  have hEq : curve H s x F = fun t => logMean (iid (Torus d L)) (m d (j+1))
      (fun y => curve H s (advance s x y) (tailPay F y) t) :=
    funext hTl.2

  have hF0 : (fun y => curve H s (advance s x y) (tailPay F y) 0) = nextLog H s j x :=
    funext fun y => (hG (advance s x y) (tailPay F y) b (hTl.1 y)).1
  have hW : (fun y => deriv (curve H s (advance s x y) (tailPay F y)) 0)
      = fun y => walk H s j (advance s x y) (tailPay F y) :=
    funext fun y => (hG (advance s x y) (tailPay F y) b (hTl.1 y)).2.2
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ → ℝ, T = fun t => tilt (iid (Torus d L)) (m d (j+1))
      (fun y => curve H s (advance s x y) (tailPay F y) t)
      (fun y => deriv (curve H s (advance s x y) (tailPay F y)) t) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ → ℝ, R = fun t => rate (iid (Torus d L)) (m d (j+1))
      (fun y => curve H s (advance s x y) (tailPay F y) t)
      (fun y => deriv (curve H s (advance s x y) (tailPay F y)) t)
      (fun y => deriv (deriv (curve H s (advance s x y) (tailPay F y))) t) := ⟨_, rfl⟩
  have hD1 : ∀ t, HasDerivAt (curve H s x F) (T t) t := by
    intro t
    rw [hEq, hTdef]
    exact (hJ t).1
  have hdD1 : deriv (curve H s x F) = T := funext fun t => (hD1 t).deriv
  have hD2 : ∀ t, HasDerivAt (deriv (curve H s x F)) (R t) t := by
    intro t
    rw [hdD1, hTdef, hRdef]
    exact (hJ t).2.1
  have hdD2 : deriv (deriv (curve H s x F)) = R := funext fun t => (hD2 t).deriv
  have hb1 : ∀ t, |T t| ≤ b := by
    intro t
    rw [hTdef]
    exact (hJ t).2.2.1
  have hb2 : ∀ t, |R t| ≤ 2 * ((j : ℝ) + 1) * b ^ 2 + 2 * b ^ 2 := by
    intro t
    rw [hRdef]
    exact (hJ t).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    show logMean (iid (Torus d L)) (m d (j+1))
        (fun y => curve H s (advance s x y) (tailPay F y) 0) = backward H s (j+1) x
    rw [hF0]
    exact hSt.2.2.2.2.symm
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdD1]
      exact hD1 t
    · rw [hdD2, hdD1, hTdef, hRdef]
      exact (hJ t).2.1
    · rw [hdD1]
      exact hb1 t
    · rw [hdD2]
      refine le_trans (hb2 t) (le_of_eq ?_)
      push_cast
      ring
  · rw [hdD1, hTdef]
    show tilt (iid (Torus d L)) (m d (j+1))
        (fun y => curve H s (advance s x y) (tailPay F y) 0)
        (fun y => deriv (curve H s (advance s x y) (tailPay F y)) 0) = walk H s (j+1) x F
    rw [hF0, hW]
    rfl

end Parisi.AuxPath.Proofs
