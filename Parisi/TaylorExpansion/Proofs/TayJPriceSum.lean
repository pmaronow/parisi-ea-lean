module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private lemma tayJ_term_le (H : ℝ) (hH1 : 1 ≤ H) (J l : ℕ) (hl : l < J) (y : ℝ)
    (hy : y ≤ H ^ (l+1)) :
    y / ((l+1).factorial : ℝ) ≤ H ^ J := by
  have hpos : (0:ℝ) < ((l+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hone : (1:ℝ) ≤ ((l+1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : (0:ℝ) ≤ H := by linarith
  have h1 : y / ((l+1).factorial : ℝ) ≤ H ^ (l+1) / ((l+1).factorial : ℝ) :=
    div_le_div_of_nonneg_right hy hpos.le
  have h2 : H ^ (l+1) / ((l+1).factorial : ℝ) ≤ H ^ (l+1) :=
    div_le_self (pow_nonneg h0 _) hone
  have h3 : H ^ (l+1) ≤ H ^ J := pow_le_pow_right₀ hH1 (by omega)
  linarith

public theorem TayJPriceSum : Parisi.TayJPriceSumStatement := by
  intro C m n f hm H hH hf
  have hm8 : (8:ℝ) ≤ ((2*m:ℕ):ℝ) := by
    exact_mod_cast (show 8 ≤ 2*m by omega)
  have hH1 : (1:ℝ) ≤ H := by linarith
  have hwc : Parisi.Spatial.wordCost C n m = H ^ (2*m) := by
    show (C * ((n+m:ℕ):ℝ)) ^ (4*m) = ((C * ((n+m:ℕ):ℝ)) ^ 2) ^ (2*m)
    rw [← pow_mul]
    congr 1
    ring
  rw [hwc]
  have hcard : ((2*m-1 : ℕ):ℝ) ≤ H := by
    have : ((2*m-1 : ℕ):ℝ) ≤ ((2*m:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    linarith
  calc ∑ l ∈ Finset.range (2*m-1), f (l+1) / ((l+1).factorial : ℝ)
      ≤ ∑ _l ∈ Finset.range (2*m-1), H ^ (2*m-1) := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' : l < 2*m-1 := Finset.mem_range.mp hl
        exact tayJ_term_le H hH1 (2*m-1) l hl' (f (l+1))
          (hf (l+1) (by omega))
    _ = ((2*m-1 : ℕ):ℝ) * H ^ (2*m-1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ H * H ^ (2*m-1) :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (by linarith) _)
    _ = H ^ (2*m) := by
        rw [← pow_succ']
        congr 1
        omega

end Parisi.TaylorExpansion.Proofs
