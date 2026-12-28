module
public import Parisi.GramDuplication.Statements.Geometry
public import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Parisi.GramDuplication.Proofs

open Parisi.GramDuplication OAI.IsingPerceptron

private lemma block_isSymm {R : Arr} (h : Gram R) (n : ℕ) :
    Matrix.IsSymm (arrayBlock realArray n R : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨hs, _⟩ := h
  apply Matrix.IsSymm.ext
  intro i j
  exact congrArg Subtype.val (hs j.val i.val)

private lemma block_quad {R : Arr} (h : Gram R) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ star x ⬝ᵥ (Matrix.mulVec (arrayBlock realArray n R) x) := by
  obtain ⟨_, hq⟩ := h
  have key : star x ⬝ᵥ (Matrix.mulVec (arrayBlock realArray n R) x)
      = ∑ i, ∑ j, x i * x j * (R i.val j.val).val := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, arrayBlock, realArray]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key]
  exact hq n x

public theorem BlockPSD : Parisi.GramDuplication.BlockPSDStatement := by
  intro R hR n
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => block_quad hR n x⟩
  exact Matrix.isHermitian_iff_isSymm.mpr (block_isSymm hR n)

end Parisi.GramDuplication.Proofs
