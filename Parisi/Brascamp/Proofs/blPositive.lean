module
public import Parisi.Brascamp.Statements.Energy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Parisi.Brascamp.Proofs

private lemma sqNorm_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < Parisi.Local.sqNorm v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun j => by
      by_contra hj
      exact h ⟨j, hj⟩)
  unfold Parisi.Local.sqNorm
  exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
    ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩

public theorem blPositive : Parisi.blPositiveStatement := by
  unfold Parisi.blPositiveStatement
  intro I _ _ n e U c x H hc hU hcurv hH hq
  have hcurv' : ∀ w : I → ℝ, c * Parisi.Local.sqNorm w ≤ Parisi.Local.secondDir U x w :=
    hcurv

  have hbound : ∀ v : Fin n → ℝ, c * Parisi.Local.sqNorm v ≤ dotProduct v (H.mulVec v) := by
    intro v
    obtain ⟨h1, h2⟩ := hq v
    rw [h2, ← h1]
    exact hcurv' (Parisi.blCoords e v)

  have hsymm : H.IsHermitian := by
    have hS := (hU.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    show Matrix.conjTranspose H = H
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, star_trivial, hH j i, hH i j]
    exact hS _ _
  refine ⟨?_, hbound⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv => ?_⟩
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hc (sqNorm_pos_of_ne_zero hv)) (hbound v)

end Parisi.Brascamp.Proofs
