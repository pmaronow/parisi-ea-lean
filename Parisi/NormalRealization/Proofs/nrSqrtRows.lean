module
public import Parisi.NormalRealization.Statements.Factor

namespace Parisi.NormalRealization.Proofs

open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma sqrt_symm_of_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (j k : I) :
    CFC.sqrt A k j = CFC.sqrt A j k := by
  have hH : (CFC.sqrt A).IsHermitian :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.isHermitian
  have h := hH.apply j k
  rw [star_trivial] at h
  exact h

private lemma sqrt_mul_sqrt_entry {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) (i k : I) :
    ∑ j, CFC.sqrt A i j * CFC.sqrt A j k = A i k := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have h : (CFC.sqrt A * CFC.sqrt A) i k = A i k := by
    rw [hsq]
  rw [Matrix.mul_apply] at h
  exact h

public theorem nrSqrtRows : Parisi.nrSqrtRowsStatement := by
  unfold Parisi.nrSqrtRowsStatement
  intro I _ _ A hA i k
  rw [← sqrt_mul_sqrt_entry A hA i k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sqrt_symm_of_nonneg A j k]

end Parisi.NormalRealization.Proofs
