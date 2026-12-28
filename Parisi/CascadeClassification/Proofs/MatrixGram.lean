module
public import Parisi.CascadeClassification.Statements.Approximation

namespace Parisi.CascadeClassification.Proofs

private theorem quadratic_nonneg_of_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * M i j := by
  have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hM a
  have e : dotProduct (star a) (Matrix.mulVec M a) = ∑ i, ∑ j, a i * a j * M i j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← e]
  exact h

private theorem entry_symm {R : Arr}
    (h : OAI.IsingPerceptron.GramDiagonal 1 (fun i j => (R i j).val)) (i j : ℕ) :
    R i j = R j i :=
  Subtype.ext (OAI.IsingPerceptron.GramDiagonal.symm h i j)

public theorem MatrixGram : Parisi.CascadeClassification.MatrixGramStatement := by
  unfold Parisi.CascadeClassification.MatrixGramStatement
  intro R h
  show ((∀ i j, R i j = R j i) ∧
      ∀ n (a : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (R i.val j.val).val) ∧
    ∀ i, (R i i).val = 1
  refine ⟨⟨fun i j => entry_symm h i j, fun n a => ?_⟩, fun i => h.2 i⟩
  exact quadratic_nonneg_of_posSemidef (fun i j : Fin n => (R i j).val) (h.1 n) a

end Parisi.CascadeClassification.Proofs
