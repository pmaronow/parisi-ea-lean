module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private lemma abs_sign_eq_one (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma abs_u_eq_one {V : Type} (σ : ℕ → V → Bool) (a b : ℕ) (x : V) :
    |Parisi.u σ a b x| = 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_eq_one, abs_sign_eq_one, one_mul]

public theorem LCHighSpin : Parisi.LCHighSpinStatement := by
  intro d L σ a b x y
  have hx : |Parisi.u σ a b x| ≤ 1 := le_of_eq (abs_u_eq_one σ a b x)
  have hy : |Parisi.u σ a b y| ≤ 1 := le_of_eq (abs_u_eq_one σ a b y)
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighSpin : Parisi.LCHighSpinStatement :=
  Parisi.LocalChain.Proofs.LCHighSpin
