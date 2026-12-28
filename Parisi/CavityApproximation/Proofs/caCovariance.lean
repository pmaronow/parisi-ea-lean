module
public import Parisi.CavityApproximation.Statements.Kernel

namespace Parisi.CavityApproximation.Proofs

private lemma caCov_entry_continuous {C : ℝ} (p : Parisi.Parameters) (n : ℕ) (i j : Fin n) :
    Continuous fun R : Parisi.Overlaps C => p.t * (R i.val j.val).val := by
  fun_prop

private lemma caCov_continuous {C : ℝ} (p : Parisi.Parameters) (n : ℕ) :
    Continuous (Parisi.caCov (C := C) p n) :=
  continuous_matrix fun i j => caCov_entry_continuous p n i j

private lemma caCov_quadForm {C : ℝ} (p : Parisi.Parameters) (n : ℕ) (R : Parisi.Overlaps C)
    (x : Fin n → ℝ) :
    dotProduct (star x) (Matrix.mulVec (Parisi.caCov p n R) x) =
      p.t * ∑ i, ∑ j, x i * x j * (R i.val j.val).val := by
  simp only [Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec, Parisi.caCov,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma caCov_isHermitian {C : ℝ} (p : Parisi.Parameters) (n : ℕ) (R : Parisi.Overlaps C)
    (hsym : ∀ i j, R i j = R j i) :
    (Parisi.caCov p n R).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Parisi.caCov, Matrix.of_apply,
    hsym j.val i.val]

private lemma caCov_diag_le {C : ℝ} (p : Parisi.Parameters) (n : ℕ) (R : Parisi.Overlaps C)
    (i : Fin n) : Parisi.caCov p n R i i ≤ p.t * C := by
  show p.t * (R i.val i.val).val ≤ p.t * C
  exact mul_le_mul_of_nonneg_left (R i.val i.val).property.2 p.ht.le

public theorem caCovariance : Parisi.caCovarianceStatement := by
  unfold Parisi.caCovarianceStatement
  intro p C n
  refine ⟨caCov_continuous p n, ?_⟩
  intro R hG
  rcases hG with ⟨hsym, hpos⟩
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨caCov_isHermitian p n R hsym, ?_⟩,
    caCov_diag_le p n R⟩
  intro x
  rw [caCov_quadForm p n R x]
  exact mul_nonneg p.ht.le (hpos n x)

end Parisi.CavityApproximation.Proofs
