module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

private theorem akRound_nonneg (x r : ℝ) (hx : 0 < x) (hr : 0 ≤ r) :
    x ^ r ≤ 1 + x ^ ⌈r⌉₊ := by
  have hxn : 0 ≤ x ^ ⌈r⌉₊ := pow_nonneg hx.le _
  by_cases h1 : x ≤ 1
  · have h2 : x ^ r ≤ 1 := Real.rpow_le_one hx.le h1 hr
    linarith
  · have h1' : 1 ≤ x := le_of_lt (not_le.mp h1)
    have h2 : x ^ r ≤ x ^ ((⌈r⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1' (Nat.le_ceil r)
    rw [Real.rpow_natCast] at h2
    linarith

public theorem AKRound : Parisi.AKRoundStatement := by
  intro x q hx
  by_cases hq : 0 ≤ q
  · have h := akRound_nonneg x q hx hq
    simp only [hq, ↓reduceIte, abs_of_nonneg hq]
    exact h
  · have hq' : q < 0 := not_le.mp hq
    have hr : 0 ≤ -q := by linarith
    have h := akRound_nonneg x⁻¹ (-q) (inv_pos.mpr hx) hr
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv, inv_pow] at h
    simp only [hq, ↓reduceIte, abs_of_neg hq']
    exact h

end Parisi.AuxKernel.Proofs
