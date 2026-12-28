module
public import Parisi.NormalRealization.Statements.Factor
public import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Parisi.NormalRealization.Proofs

private theorem rectGram_posSemidef (I J : Type) [Fintype I] [Fintype J]
    (B : I → J → ℝ) :
    (Matrix.of B * Matrix.conjTranspose (Matrix.of B)).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (Matrix.of B)

public theorem nrRectPSD : Parisi.nrRectPSDStatement := by
  intro I J _ _ A B h
  have hA : Matrix.of B * Matrix.conjTranspose (Matrix.of B) = A := by
    ext i k
    rw [Matrix.mul_apply, ← h i k]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  have hM := rectGram_posSemidef I J B
  rw [hA] at hM
  exact hM

end Parisi.NormalRealization.Proofs
