module
public import Parisi.HilbertRepresentation.Statements.Triangle

namespace Parisi.HilbertRepresentation.Proofs

private lemma hrMatrix_isHermitian (R : Parisi.Arr) (hR : Parisi.Gram R) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => Parisi.hrEntries R i.val j.val)).IsHermitian := by
  unfold Parisi.Gram at hR
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply, Parisi.hrEntries, star_trivial]
  exact congrArg Subtype.val (hR.1 j.val i.val)

private lemma hrMatrix_quad (R : Parisi.Arr) (hR : Parisi.Gram R) (n : ℕ) (a : Fin n → ℝ) :
    0 ≤ dotProduct (star a)
      (Matrix.mulVec (Matrix.of (fun i j : Fin n => Parisi.hrEntries R i.val j.val)) a) := by
  unfold Parisi.Gram at hR
  have h := hR.2 n a
  have key : dotProduct (star a)
      (Matrix.mulVec (Matrix.of (fun i j : Fin n => Parisi.hrEntries R i.val j.val)) a)
      = ∑ i, ∑ j, a i * a j * (R i.val j.val).val := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Parisi.hrEntries, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  exact h

public theorem HrMatrix : Parisi.HrMatrixStatement := by
  unfold Parisi.HrMatrixStatement
  intro R hR n
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hrMatrix_isHermitian R hR n)
    (hrMatrix_quad R hR n)

end Parisi.HilbertRepresentation.Proofs
