module
public import Parisi.TorusSpectrum.Statements.Rank
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Parisi.TorusSpectrum.Proofs

private lemma chord_weighted (h x : ℝ) (hw1 : 0 ≤ (1 + x) / 2) (hw2 : 0 ≤ (1 - x) / 2) :
    Real.exp (h * x) ≤ (1 + x) / 2 * Real.exp h + (1 - x) / 2 * Real.exp (-h) := by
  have hsum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
  have hc := convexOn_exp.2 (Set.mem_univ h) (Set.mem_univ (-h)) hw1 hw2 hsum
  have harg : (1 + x) / 2 * h + (1 - x) / 2 * -h = h * x := by ring
  simp only [smul_eq_mul] at hc
  rw [harg] at hc
  exact hc

private lemma chord_affine (h x : ℝ) :
    (1 + x) / 2 * Real.exp h + (1 - x) / 2 * Real.exp (-h) =
      Real.cosh h + x * ((Real.exp h - Real.exp (-h)) / 2) := by
  rw [Real.cosh_eq]
  ring

public theorem TSChord : Parisi.TSChordStatement := by
  intro h x hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hw1 : 0 ≤ (1 + x) / 2 := by linarith
  have hw2 : 0 ≤ (1 - x) / 2 := by linarith
  have hb := chord_weighted h x hw1 hw2
  rw [chord_affine h x] at hb
  exact hb

end Parisi.TorusSpectrum.Proofs
