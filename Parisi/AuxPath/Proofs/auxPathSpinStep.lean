module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial MeasureTheory

variable {A : Type} [MeasurableSpace A]

private theorem tilt_facts (hT : Parisi.auxPathTiltStatement) {μ : Law A} {a b c : ℝ}
    {f g h : ℝ → A → ℝ} (hfam : family μ a b c f g h) :
    (∀ t, normalized μ a (f t)) ∧
    ∀ t, deriv (fun s => logMean μ a (f s)) t = tilt μ a (f t) (g t) ∧
      deriv (fun s => tilt μ a (f s) (g s)) t = rate μ a (f t) (g t) (h t) := by
  obtain ⟨hreg, hjet⟩ := hT A μ a b c f g h hfam
  exact ⟨fun t => (hreg t).2, fun t => ⟨(hjet t).1.deriv, (hjet t).2.1.deriv⟩⟩

private theorem spinLine_zero {d : Dim} {L : Side} (H B : Cube d L → ℝ) (j : ℕ)
    (z : Vec d L) : spinLine H B j z 0 = backward H 1 j z := by
  unfold spinLine
  simp only [zero_mul, add_zero]

private theorem spinLine_succ {d : Dim} {L : Side} (H B : Cube d L → ℝ) (j : ℕ)
    (x : Vec d L) (t : ℝ) :
    spinLine H B (j+1) x t = logMean (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) t) := rfl

public theorem auxPathSpinStep : Parisi.auxPathSpinStepStatement := by
  unfold Parisi.auxPathSpinStepStatement
  intro hT hB hR d L H B j x
  dsimp only
  intro hfam'
  obtain ⟨b, c, hfam⟩ := hfam'
  obtain ⟨hnorm, hd⟩ := tilt_facts hT hfam
  have hR' := hR hB (Torus d L → ℝ) (iid (Torus d L)) (m d (j+1)) b c _ _ _ hfam (hnorm 0)

  have hD1 : deriv (spinLine H B (j+1) x) = fun t => tilt (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) t)
      (fun y => deriv (fun s => spinLine H B j (advance 1 x y) s) t) := by
    funext t
    rw [show spinLine H B (j+1) x = fun s => logMean (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) s) from funext (spinLine_succ H B j x)]
    exact (hd t).1
  have hdOne : dOne H B (j+1) x = tilt (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) 0) (fun y => dOne H B j (advance 1 x y)) := by
    show deriv (spinLine H B (j+1) x) 0 = _
    rw [hD1]
    rfl
  have hdTwo : dTwo H B (j+1) x = rate (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) 0) (fun y => dOne H B j (advance 1 x y))
      (fun y => dTwo H B j (advance 1 x y)) := by
    show deriv (deriv (spinLine H B (j+1) x)) 0 = _
    rw [hD1]
    exact (hd 0).2

  have hN : (fun y => spinLine H B j (advance 1 x y) 0) = nextLog H 1 j x :=
    funext fun y => spinLine_zero H B j (advance 1 x y)
  have hstep1 : tilt (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) 0) (fun y => dOne H B j (advance 1 x y))
      = step H 1 j x (fun y => dOne H B j (advance 1 x y)) := by
    unfold step
    rw [hN]
  have hstep2 : tilt (iid (Torus d L)) (m d (j+1))
      (fun y => spinLine H B j (advance 1 x y) 0)
      (fun y => dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2)
      = step H 1 j x
        (fun y => dTwo H B j (advance 1 x y) + m d (j+1) * dOne H B j (advance 1 x y) ^ 2) := by
    unfold step
    rw [hN]
  unfold Parisi.AuxPath.updateRate
  dsimp only
  constructor
  · exact hdOne.trans hstep1
  · rw [hdTwo, hdOne, ← hstep2]
    exact hR'

end Parisi.AuxPath.Proofs
