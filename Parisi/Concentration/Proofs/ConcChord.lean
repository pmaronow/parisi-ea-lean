module
public import Parisi.Concentration.Statements.Density

namespace Parisi.Concentration.Proofs

open Set

private theorem convexOn_of_lines {E : Type} [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (h : ∀ x w : E, ConvexOn ℝ univ (fun s : ℝ => F (x + s • w))) :
    ConvexOn ℝ univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hline := (h x (y - x)).2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have h0 : x + (0 : ℝ) • (y - x) = x := by rw [zero_smul, add_zero]
  have h1 : x + (1 : ℝ) • (y - x) = y := by rw [one_smul, add_sub_cancel]
  have hb0 : a • (0 : ℝ) + b • (1 : ℝ) = b := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
  have hlin : F (x + b • (y - x)) ≤ a • F x + b • F y := by
    simpa only [h0, h1, hb0] using hline
  have e : x + b • (y - x) = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  rw [← e]
  exact hlin

public theorem ConcChord : Parisi.ConcChordStatement := by
  unfold Parisi.ConcChordStatement
  intro I _ F h
  exact convexOn_of_lines F h

end Parisi.Concentration.Proofs
