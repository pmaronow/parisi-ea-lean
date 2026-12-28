module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

private lemma exp_mul_exp_neg_mul_one (y : ℝ) :
    Real.exp (1 * y) * Real.exp ((-1) * y) = 1 := by
  have h : (1 : ℝ) * y + (-1) * y = 0 := by ring
  rw [← Real.exp_add, h, Real.exp_zero]

private lemma tilt_product_eq_sq (w y : ℝ) :
    w * Real.exp (1 * y) * (w * Real.exp ((-1) * y)) = w ^ 2 := by
  have e := exp_mul_exp_neg_mul_one y
  calc w * Real.exp (1 * y) * (w * Real.exp ((-1) * y))
      = w ^ 2 * (Real.exp (1 * y) * Real.exp ((-1) * y)) := by ring
    _ = w ^ 2 := by rw [e, mul_one]

public theorem BranchReciprocal : Parisi.BranchReciprocalStatement := by
  unfold Parisi.BranchReciprocalStatement
  intro X _ w Y hw
  have hw' : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 := hw
  obtain ⟨hnn, hsum⟩ := hw'
  have key := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset X)
    (r := w) (f := fun τ => w τ * Real.exp (1 * Y τ))
    (g := fun τ => w τ * Real.exp ((-1) * Y τ))
    (fun τ _ => mul_nonneg (hnn τ) (Real.exp_pos _).le)
    (fun τ _ => mul_nonneg (hnn τ) (Real.exp_pos _).le)
    (fun τ _ => le_of_eq (tilt_product_eq_sq (w τ) (Y τ)).symm)
  have key' : (∑ τ, w τ) ^ 2 ≤
      (∑ τ, w τ * Real.exp (1 * Y τ)) * (∑ τ, w τ * Real.exp ((-1) * Y τ)) := key
  have h1 : (∑ τ, w τ) ^ 2 = 1 := by
    rw [hsum]; norm_num
  show 1 ≤ (∑ τ, w τ * Real.exp (1 * Y τ)) * (∑ τ, w τ * Real.exp ((-1) * Y τ))
  linarith [key', h1]

end Parisi.Branch.Proofs
