module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

private theorem gram_transfer_symm (R : Parisi.Arr)
    (h : OAI.IsingPerceptron.GramDiagonal 1 (Parisi.CascadeSamples.realEntries R)) (i j : ℕ) :
    R i j = R j i :=
  Subtype.ext (OAI.IsingPerceptron.GramDiagonal.symm h i j)

private theorem gram_transfer_quad_eq (R : Parisi.Arr) (n : ℕ) (a : Fin n → ℝ) :
    ∑ i, ∑ j, a i * a j * (R i.val j.val).val =
      dotProduct (star a)
        (Matrix.mulVec (fun i j : Fin n => Parisi.CascadeSamples.realEntries R i.val j.val) a) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold Parisi.CascadeSamples.realEntries
  ring

private theorem gram_transfer_quad_nonneg (R : Parisi.Arr)
    (h : OAI.IsingPerceptron.GramDiagonal 1 (Parisi.CascadeSamples.realEntries R)) (n : ℕ)
    (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val := by
  rw [gram_transfer_quad_eq R n a]
  exact (h.1 n).dotProduct_mulVec_nonneg a

public theorem GramTransfer : Parisi.CascadeSamples.GramTransferStatement := by
  unfold Parisi.CascadeSamples.GramTransferStatement
  intro R hR
  exact ⟨⟨gram_transfer_symm R hR, fun n a => gram_transfer_quad_nonneg R hR n a⟩,
    fun i => hR.2 i⟩

end Parisi.CascadeSamples.Proofs
