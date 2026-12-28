module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open Finset

private lemma factor_le (t : ℝ) (ht : 0 ≤ t) (n m k : ℕ) (hk : k < 2*m) :
    t * (2 * (((n+2*k : ℕ) : ℝ)^2)) ≤ 32 * (1+t) * ((n:ℝ)+m)^2 := by
  have hkn : n + 2*k ≤ 4*(n+m) := by omega
  have hkR : ((n+2*k : ℕ) : ℝ) ≤ 4*((n:ℝ)+m) := by exact_mod_cast hkn
  have h0 : (0:ℝ) ≤ ((n+2*k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : ((n+2*k : ℕ) : ℝ)^2 ≤ (4*((n:ℝ)+m))^2 := by nlinarith [hkR, h0]
  have h1 : t * (2 * ((n+2*k : ℕ) : ℝ)^2) ≤ t * (2 * (4*((n:ℝ)+m))^2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) ht
  have h2 : (0:ℝ) ≤ 32 * ((n:ℝ)+m)^2 := by positivity
  have h3 : t * (2 * (4*((n:ℝ)+m))^2) = 32 * t * ((n:ℝ)+m)^2 := by ring
  nlinarith [h1, h2, h3]

private lemma xsCoeff_le_pow (t : ℝ) (ht : 0 ≤ t) (n m j : ℕ) (hj : j ≤ 2*m) :
    xsCoeff t n j ≤ (32 * (1+t) * ((n:ℝ)+m)^2)^j := by
  unfold xsCoeff
  have key : ∏ k ∈ range j, t * (2 * (((n+2*k : ℕ) : ℝ)^2))
      ≤ ∏ _k ∈ range j, (32 * (1+t) * ((n:ℝ)+m)^2) :=
    Finset.prod_le_prod₀
      (fun k _ => mul_nonneg ht (mul_nonneg (by norm_num) (sq_nonneg _)))
      (fun k hk => factor_le t ht n m k (by
        have := Finset.mem_range.mp hk
        omega))
  rw [Finset.prod_const, Finset.card_range] at key
  exact key

private lemma xsCoeff_nonneg (t : ℝ) (ht : 0 ≤ t) (n j : ℕ) : 0 ≤ xsCoeff t n j := by
  unfold xsCoeff
  exact Finset.prod_nonneg (fun k _ => mul_nonneg ht (mul_nonneg (by norm_num) (sq_nonneg _)))

public theorem XsCoeff : Parisi.XsCoeffStatement := by
  intro t ht n m hm
  have ht0 : 0 ≤ t := ht.le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hmR : (0:ℝ) ≤ m := Nat.cast_nonneg _
  set D : ℝ := 32 * (1+t) * ((n:ℝ)+m)^2 with hD

  have hS1 : (1:ℝ) ≤ (n:ℝ)+m := by linarith
  have hS : (n:ℝ)+m ≤ ((n:ℝ)+m)^2 := by nlinarith
  have hDS : 32 * ((n:ℝ)+m)^2 ≤ D := by
    rw [hD]
    nlinarith [mul_nonneg ht0 (sq_nonneg ((n:ℝ)+m))]
  have hD2 : ((2*m : ℕ) : ℝ) ≤ D := by
    push_cast
    nlinarith
  have hD1 : (1:ℝ) ≤ D := by
    have : (1:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*m)
    linarith
  have hDnn : 0 ≤ D := by linarith
  have hterm : ∀ j ∈ range (2*m), xsCoeff t n j / (Nat.factorial j : ℝ) ≤ D^(2*m-1) := by
    intro j hj
    have hj' : j < 2*m := Finset.mem_range.mp hj
    have hc : xsCoeff t n j ≤ D^j := xsCoeff_le_pow t ht0 n m j (by omega)
    have hfac1 : (1:ℕ) ≤ Nat.factorial j := Nat.factorial_pos j
    have hfac : (1:ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast hfac1
    calc xsCoeff t n j / (Nat.factorial j : ℝ) ≤ xsCoeff t n j :=
          div_le_self (xsCoeff_nonneg t ht0 n j) hfac
      _ ≤ D^j := hc
      _ ≤ D^(2*m-1) := pow_le_pow_right₀ hD1 (by omega)
  calc ∑ j ∈ range (2*m), xsCoeff t n j / (Nat.factorial j : ℝ)
      ≤ ∑ _j ∈ range (2*m), D^(2*m-1) := Finset.sum_le_sum hterm
    _ = ((2*m : ℕ) : ℝ) * D^(2*m-1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ D * D^(2*m-1) := mul_le_mul_of_nonneg_right hD2 (pow_nonneg hDnn _)
    _ = D^(2*m-1+1) := (pow_succ' D (2*m-1)).symm
    _ = D^(2*m) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]

end Parisi.ExchangeScore.Proofs
