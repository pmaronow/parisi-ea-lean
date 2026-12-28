module
public import Parisi.PinCoefficients.Statements.Moment
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

namespace Parisi.PinCoefficients.Proofs

private lemma abs_signed_sum_le (X : Type) [Fintype X] (m F Q : X → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hF : ∀ x, |F x| ≤ 1) :
    |∑ x, m x * F x * Real.exp (Q x)| ≤ ∑ x, m x * Real.exp (Q x) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  have he : 0 ≤ m x * Real.exp (Q x) := mul_nonneg (hm x) (Real.exp_pos _).le
  calc |m x * F x * Real.exp (Q x)|
      = (m x * Real.exp (Q x)) * |F x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hm x), abs_of_pos (Real.exp_pos _)]
        ring
    _ ≤ (m x * Real.exp (Q x)) * 1 := mul_le_mul_of_nonneg_left (hF x) he
    _ = m x * Real.exp (Q x) := mul_one _

private lemma jensen_pow_weighted (X : Type) [Fintype X] (m Y : X → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hsum : ∑ x, m x = 1) (hY : ∀ x, 0 ≤ Y x) (n : ℕ) :
    (∑ x, m x * Y x) ^ n ≤ ∑ x, m x * Y x ^ n := by
  have hc : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ n) := convexOn_pow n
  have h : (fun x : ℝ => x ^ n) (∑ x, m x • Y x)
      ≤ ∑ x, m x • (fun x : ℝ => x ^ n) (Y x) :=
    hc.map_sum_le (fun x _ => hm x) hsum (fun x _ => Set.mem_Ici.mpr (hY x))
  simpa only [smul_eq_mul] using h

public theorem PCMomJensen : Parisi.PCMomJensenStatement := by
  intro X _ m F Q U n hm hsum hF hU _hn
  have hS : |∑ x, m x * F x * Real.exp (Q x)| ≤ ∑ x, m x * Real.exp (Q x) :=
    abs_signed_sum_le X m F Q hm hF
  have h1 : |∑ x, m x * F x * Real.exp (Q x)| ^ n ≤ (∑ x, m x * Real.exp (Q x)) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) hS n
  have h2 : (∑ x, m x * Real.exp (Q x)) ^ n ≤ ∑ x, m x * (Real.exp (Q x)) ^ n :=
    jensen_pow_weighted X m (fun x => Real.exp (Q x)) hm hsum
      (fun x => (Real.exp_pos _).le) n
  have h3 : ∀ x, m x * (Real.exp (Q x)) ^ n = m x * Real.exp ((n : ℝ) * Q x) := by
    intro x
    rw [Real.exp_nat_mul]
  calc U * |∑ x, m x * F x * Real.exp (Q x)| ^ n
      ≤ U * (∑ x, m x * Real.exp (Q x)) ^ n := mul_le_mul_of_nonneg_left h1 hU
    _ ≤ U * ∑ x, m x * (Real.exp (Q x)) ^ n := mul_le_mul_of_nonneg_left h2 hU
    _ = ∑ x, U * Real.exp ((n : ℝ) * Q x) * m x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h3 x]
        ring

end Parisi.PinCoefficients.Proofs
