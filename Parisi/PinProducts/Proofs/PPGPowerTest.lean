module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

private lemma abs_pow_le_exp_of_le (n k : ℕ) (hk : k ≤ n) (x : ℝ) :
    |x| ^ k ≤ Real.exp ((n : ℝ) * |x|) := by
  have h1 : |x| ≤ Real.exp |x| := by
    linarith [Real.add_one_le_exp |x|]
  have h2 : |x| ^ k ≤ (Real.exp |x|) ^ k :=
    pow_le_pow_left₀ (abs_nonneg x) h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : (k : ℝ) * |x| ≤ (n : ℝ) * |x| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg x)
  exact h2.trans (Real.exp_le_exp.mpr h3)

private lemma pow_bound_aux (n : ℕ) (x : ℝ) :
    |x| ^ n + (n : ℝ) * |x| ^ (n - 1) ≤ Real.exp (((n : ℝ) + 1) * (1 + |x|)) := by
  have hA : |x| ^ n ≤ Real.exp ((n : ℝ) * |x|) :=
    abs_pow_le_exp_of_le n n le_rfl x
  have hB : |x| ^ (n - 1) ≤ Real.exp ((n : ℝ) * |x|) :=
    abs_pow_le_exp_of_le n (n - 1) (Nat.sub_le n 1) x
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := by
    linarith [Real.add_one_le_exp (n : ℝ)]
  have hE : 0 ≤ Real.exp ((n : ℝ) * |x|) := (Real.exp_pos _).le
  have h1 : |x| ^ n + (n : ℝ) * |x| ^ (n - 1)
      ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) * |x|) := by
    calc |x| ^ n + (n : ℝ) * |x| ^ (n - 1)
        ≤ Real.exp ((n : ℝ) * |x|) + (n : ℝ) * Real.exp ((n : ℝ) * |x|) :=
          add_le_add hA (mul_le_mul_of_nonneg_left hB hn0)
      _ = ((n : ℝ) + 1) * Real.exp ((n : ℝ) * |x|) := by ring
  have h2 : ((n : ℝ) + 1) * Real.exp ((n : ℝ) * |x|)
      ≤ Real.exp (n : ℝ) * Real.exp ((n : ℝ) * |x|) :=
    mul_le_mul_of_nonneg_right hn1 hE
  have h3 : Real.exp (n : ℝ) * Real.exp ((n : ℝ) * |x|)
      ≤ Real.exp (((n : ℝ) + 1) * (1 + |x|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg x]
  exact h1.trans (h2.trans h3)

private lemma pow_deriv_eq (n : ℕ) :
    deriv (fun x : ℝ => x ^ n) = fun x => (n : ℝ) * x ^ (n - 1) := by
  funext x
  exact (hasDerivAt_pow n x).deriv

public theorem PPGPowerTest : Parisi.PPGPowerTestStatement := by
  intro n
  dsimp only
  have hd := pow_deriv_eq n
  refine ⟨by fun_prop, ⟨(n : ℝ) + 1, by positivity, fun x => ?_⟩, hd⟩
  rw [hd]
  dsimp only
  rw [abs_pow, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  exact pow_bound_aux n x

end Parisi.PinProducts.Proofs
