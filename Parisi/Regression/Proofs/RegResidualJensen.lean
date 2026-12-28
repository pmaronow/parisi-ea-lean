module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

private theorem resid_exp_split {I : Type} [Fintype I] (q M : ℝ) (w z : I → ℝ) :
    Real.exp (q * (M + ∑ j, w j * z j)) =
      Real.exp (q * M) * Real.exp (Parisi.Local.lin (fun j => q * w j) z) := by
  rw [← Real.exp_add]
  congr 1
  unfold Parisi.Local.lin
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem resid_sqNorm_nonneg {I : Type} [Fintype I] (b : I → ℝ) :
    0 ≤ Parisi.Local.sqNorm b := by
  unfold Parisi.Local.sqNorm
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

public theorem RegResidualJensen : Parisi.RegResidualJensenStatement := by
  unfold Parisi.RegResidualJensenStatement
  intro p C s hG hdec q a x
  have hG' : ∀ b : s.U → ℝ,
      ∫ z, Real.exp (Parisi.Local.lin b z) ∂(Parisi.iid s.U).toMeasure =
        Real.exp (Parisi.Local.sqNorm b / 2) :=
    fun b => (hG b).2
  have hpt : ∀ z : s.U → ℝ,
      Real.exp (q * Parisi.regY (Parisi.regJ p s x.1 z) (x.2 a)) =
        Real.exp (q * Parisi.regM p s a x) *
          Real.exp (Parisi.Local.lin
            (fun j => q * (Parisi.regSD p s j * Parisi.sign (x.2 a j))) z) := by
    intro z
    rw [hdec x z a]
    exact resid_exp_split q (Parisi.regM p s a x)
      (fun j => Parisi.regSD p s j * Parisi.sign (x.2 a j)) z
  have hEq : Parisi.regAfter p s (Parisi.regExpMark q a) x =
      Real.exp (q * Parisi.regM p s a x) *
        ∫ z, Real.exp (Parisi.Local.lin
          (fun j => q * (Parisi.regSD p s j * Parisi.sign (x.2 a j))) z)
          ∂(Parisi.iid s.U).toMeasure := by
    unfold Parisi.regAfter
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    exact hpt z
  rw [hEq, hG' (fun j => q * (Parisi.regSD p s j * Parisi.sign (x.2 a j)))]
  have hnn : 0 ≤ Parisi.Local.sqNorm
      (fun j => q * (Parisi.regSD p s j * Parisi.sign (x.2 a j))) / 2 :=
    div_nonneg (resid_sqNorm_nonneg _) (by norm_num)
  exact le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp hnn)

end Parisi.Regression.Proofs
