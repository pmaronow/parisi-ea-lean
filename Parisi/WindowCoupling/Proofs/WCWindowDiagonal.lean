module
public import Parisi.WindowCoupling.Statements.Labels

namespace Parisi.WindowCoupling.Proofs

private lemma sign_mul_self_eq_one (b : Bool) : Parisi.sign b * Parisi.sign b = 1 := by
  cases b <;> norm_num [Parisi.sign]

private lemma u_diag_eq_one {V : Type} (σ : ℕ → Parisi.Spin V) (i : ℕ) (x : V) :
    Parisi.u σ i i x = 1 :=
  sign_mul_self_eq_one (σ i x)

public theorem WCWindowDiagonal : Parisi.WCWindowDiagonalStatement := by
  intro V A h σ i
  have hcard : (A.val.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr A.property).ne'
  rw [h σ i i]
  simp only [u_diag_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self hcard

end Parisi.WindowCoupling.Proofs
