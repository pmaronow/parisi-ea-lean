module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

private theorem sign_mul_le_abs (b : Bool) (x : ℝ) : Parisi.sign b * x ≤ |x| := by
  cases b
  · simp [Parisi.sign, neg_le_abs]
  · simp [Parisi.sign, le_abs_self]

private theorem sign_faChoose_mul (x : ℝ) :
    Parisi.sign (Parisi.faChoose x) * x = |x| := by
  by_cases h : 0 ≤ x
  · have hc : Parisi.faChoose x = true := decide_eq_true h
    rw [hc, abs_of_nonneg h]
    simp [Parisi.sign]
  · have hc : Parisi.faChoose x = false := decide_eq_false h
    rw [hc, abs_of_neg (not_le.mp h)]
    simp [Parisi.sign]

public theorem faSignMax : Parisi.faSignMaxStatement := by
  unfold Parisi.faSignMaxStatement
  intro I _ _ A x hA
  unfold Parisi.Local.maxVal
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro v _
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ => sign_mul_le_abs (v r) (x r)) hA
  · have hw : A * ∑ r, |x r| = A * ∑ r, Parisi.sign (Parisi.faChoose (x r)) * x r := by
      congr 1
      exact Finset.sum_congr rfl fun r _ => (sign_faChoose_mul (x r)).symm
    rw [hw]
    exact Finset.le_sup' (fun v : I → Bool => A * ∑ r, Parisi.sign (v r) * x r)
      (Finset.mem_univ _)

end Parisi.Factor.Proofs
