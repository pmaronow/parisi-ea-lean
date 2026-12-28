module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath Parisi.Spatial

private theorem m_diff_eq (d : Dim) (j : ℕ) :
    m d j - m d (j+1) = 1 / (levels d : ℝ) := by
  unfold m
  push_cast
  ring

private theorem posAt_zero_eq {d : Dim} {L : Side} {j : ℕ}
    (s : ℝ) (x : Vec d L) (w : Hist d L j) : posAt s x w 0 = x := by
  funext a
  simp [posAt]

private theorem sum_tail_split {d : Dim} {L : Side} {j : ℕ}
    (hpos : ∀ (s : ℝ) (x y : Vec d L) (w : Hist d L j) (k : ℕ),
      posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1) = posAt s (advance s x y) w k)
    (H : Cube d L → ℝ) (s : ℝ) (x y : Vec d L) (w : Hist d L j) :
    (∑ k ∈ Finset.range (j+1),
        backward H s (j+1 - (k+1)) (posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1)))
      = (∑ k ∈ Finset.range j, backward H s (j - (k+1)) (posAt s (advance s x y) w (k+1)))
        + backward H s j (advance s x y) := by
  rw [Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have hk : j + 1 - (k + 1 + 1) = j - (k + 1) := by omega
    rw [hk, hpos s x y w (k+1)]
  · have h0 : j + 1 - (0 + 1) = j := by omega
    rw [h0, hpos s x y w 0, posAt_zero_eq]

private theorem logD_cons_split {d : Dim} {L : Side} {j : ℕ}
    (hpos : ∀ (s : ℝ) (x y : Vec d L) (w : Hist d L j) (k : ℕ),
      posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1) = posAt s (advance s x y) w k)
    (H : Cube d L → ℝ) (s : ℝ) (x y : Vec d L) (w : Hist d L j) (σ : Cube d L) :
    logD H s (j+1) x (Fin.cons y w : Hist d L (j+1)) σ
      = m d (j+1) * (nextLog H s j x y - backward H s (j+1) x)
        + logD H s j (advance s x y) w σ := by
  simp only [logD, nextLog]
  rw [sum_tail_split hpos H s x y w, hpos s x y w j]
  linear_combination (backward H s j (advance s x y)) * m_diff_eq d j

public theorem auxPathDensityStep : Parisi.auxPathDensityStepStatement := by
  unfold Parisi.auxPathDensityStepStatement
  intro hpos d L H s j x y w σ
  have hp : ∀ (s : ℝ) (x y : Vec d L) (w : Hist d L j) (k : ℕ),
      posAt s x (Fin.cons y w : Hist d L (j+1)) (k+1) = posAt s (advance s x y) w k :=
    fun s x y w k => hpos d L s x y j w k
  unfold coeff
  rw [logD_cons_split hp H s x y w σ, Real.exp_add]

end Parisi.AuxPath.Proofs
