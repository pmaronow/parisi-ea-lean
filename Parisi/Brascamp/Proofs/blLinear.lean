module
public import Parisi.Brascamp.Statements.Moments

namespace Parisi.Brascamp.Proofs

private lemma bl_linear_coords {I : Type} [Fintype I] [DecidableEq I]
    (b : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    b x = ∑ i, x i * b (fun j => if i = j then 1 else 0) := by
  have h := LinearMap.pi_apply_eq_sum_univ b.toLinearMap x
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
  exact h

private lemma bl_term (p q c : ℝ) (hc : 0 < c) :
    -(p ^ 2 / c) ≤ q * p + c / 4 * q ^ 2 := by
  have key : q * p + c / 4 * q ^ 2 + p ^ 2 / c = (p + c / 2 * q) ^ 2 / c := by
    field_simp
    ring
  have hnn : 0 ≤ (p + c / 2 * q) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  linarith

public theorem blLinear : Parisi.blLinearStatement := by
  intro I _ _ b c hc
  refine ⟨∑ i, b (fun j => if i = j then 1 else 0) ^ 2 / c, fun x => ?_⟩
  rw [bl_linear_coords b x]
  unfold Parisi.Local.sqNorm
  calc -(∑ i, b (fun j => if i = j then 1 else 0) ^ 2 / c)
      = ∑ i, -(b (fun j => if i = j then 1 else 0) ^ 2 / c) :=
        by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (x i * b (fun j => if i = j then 1 else 0)
          + c / 4 * x i ^ 2) :=
        Finset.sum_le_sum fun i _ => bl_term _ _ _ hc
    _ = ∑ i, x i * b (fun j => if i = j then 1 else 0)
          + c / 4 * ∑ i, x i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

end Parisi.Brascamp.Proofs
