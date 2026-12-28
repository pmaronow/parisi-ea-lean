module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open Parisi.Spatial Parisi.AuxPath

private theorem posAt_zero_eq {d : Dim} {L : Side} (s : ℝ) (x : Vec d L)
    (w : Hist d L 0) : posAt s x w 0 = x := by
  funext a
  simp [posAt]

private theorem curve_zero_eq {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F : Pay d L 0) (t : ℝ) :
    curve H s x F t = Real.log (partition (fun σ => endEnergy H x σ + t * F Fin.elim0 σ)) := by
  show Real.log (partition (fun σ => endEnergy H (posAt s x Fin.elim0 0) σ + t * F Fin.elim0 σ)) = _
  rw [posAt_zero_eq]

private theorem walk_zero_eq {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F : Pay d L 0) :
    walk H s 0 x F = spinAvg (endEnergy H x) (F Fin.elim0) := rfl

private theorem backward_zero_eq {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) :
    backward H s 0 x = Real.log (partition (fun σ => endEnergy H x σ)) := rfl

public theorem auxPathCurveZero : Parisi.auxPathCurveZeroStatement := by
  unfold auxPathCurveZeroStatement
  intro hJet d L H s
  unfold goodCurve
  intro x F b hb
  obtain ⟨hb0, -, hbF⟩ : 0 ≤ b ∧ Measurable (Function.uncurry F) ∧ ∀ w σ, |F w σ| ≤ b := hb
  dsimp only
  have hj := hJet d L (endEnergy H x) (F Fin.elim0) b hb0 (hbF Fin.elim0)
  dsimp only at hj
  have hf : curve H s x F = fun t => Real.log (partition (fun σ => endEnergy H x σ + t * F Fin.elim0 σ)) :=
    funext (curve_zero_eq H s x F)
  have hg : deriv (curve H s x F) =
      fun t => spinAvg (fun σ => endEnergy H x σ + t * F Fin.elim0 σ) (F Fin.elim0) := by
    rw [hf]
    funext t
    exact (hj t).1.deriv
  have hh : deriv (deriv (curve H s x F)) =
      fun t => spinAvg (fun σ => endEnergy H x σ + t * F Fin.elim0 σ) (fun σ => F Fin.elim0 σ ^ 2)
        - (spinAvg (fun σ => endEnergy H x σ + t * F Fin.elim0 σ) (F Fin.elim0)) ^ 2 := by
    rw [hg]
    funext t
    exact (hj t).2.1.deriv
  have hc : (2 * (((0 : ℕ) : ℝ) + 1) * b ^ 2) = 2 * b ^ 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [curve_zero_eq, backward_zero_eq]
    simp only [zero_mul, add_zero]
  · rw [hh, hg, hf, hc]
    exact hj
  · rw [hg, walk_zero_eq]
    simp only [zero_mul, add_zero]

end Parisi.AuxPath.Proofs
