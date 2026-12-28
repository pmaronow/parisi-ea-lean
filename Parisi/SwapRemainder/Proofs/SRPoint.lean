module
public import Parisi.SwapRemainder.Statements.Signed

namespace Parisi.SwapRemainder.Proofs

private theorem srNat_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private theorem srWordCost_one_le (C : ℝ) (n m : ℕ) (hC : 1 ≤ C) (hn : 1 ≤ n) :
    1 ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  have hn1 : (1:ℝ) ≤ ((n + m : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + m by omega)
  have hb : (1:ℝ) ≤ C * ((n + m : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hC hn1
  exact one_le_pow₀ hb

private theorem srWordCost_double (C : ℝ) (n m : ℕ) :
    Parisi.Spatial.wordCost (2 * C) n m = (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  rw [show (2:ℝ) * C * ((n + m : ℕ) : ℝ) = 2 * (C * ((n + m : ℕ) : ℝ)) by ring, mul_pow]

private theorem srTwo_mul_le (m : ℕ) : (2 * (m:ℝ)) ≤ (2:ℝ) ^ (4 * m) := by
  have hnat : 2 * m ≤ 2 ^ (4 * m) :=
    le_of_lt (lt_of_lt_of_le (srNat_lt_two_pow (2 * m))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact_mod_cast hnat

private theorem srTerm_bound (C u : ℝ) (n m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j < 2 * m, |f j| ≤ Parisi.Spatial.wordCost C n m * u) :
    ∀ j ∈ Finset.range (2 * m),
      |f j / (j.factorial : ℝ)| ≤ Parisi.Spatial.wordCost C n m * u := by
  intro j hj
  have hj' : j < 2 * m := Finset.mem_range.mp hj
  have h1 : 1 ≤ j.factorial := Nat.factorial_pos j
  have hfac : (1:ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast h1
  have hpos : (0:ℝ) < (j.factorial : ℝ) := by linarith
  calc |f j / (j.factorial : ℝ)| = |f j| / (j.factorial : ℝ) := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ |f j| := div_le_self (abs_nonneg _) hfac
    _ ≤ Parisi.Spatial.wordCost C n m * u := hf j hj'

private theorem srSum_bound (C u : ℝ) (n m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j < 2 * m, |f j| ≤ Parisi.Spatial.wordCost C n m * u) :
    |∑ j ∈ Finset.range (2 * m), f j / (j.factorial : ℝ)| ≤
      (2 * (m:ℝ)) * (Parisi.Spatial.wordCost C n m * u) := by
  calc |∑ j ∈ Finset.range (2 * m), f j / (j.factorial : ℝ)|
      ≤ ∑ j ∈ Finset.range (2 * m), |f j / (j.factorial : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * m), (Parisi.Spatial.wordCost C n m * u) :=
        Finset.sum_le_sum (fun j hj => srTerm_bound C u n m f hf j hj)
    _ = (2 * (m:ℝ)) * (Parisi.Spatial.wordCost C n m * u) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

public theorem SRPoint : Parisi.SRPointStatement := by
  unfold Parisi.SRPointStatement
  intro C u v n m f hC hu hv hn _hm hf
  have hW1 : 1 ≤ Parisi.Spatial.wordCost C n m := srWordCost_one_le C n m hC hn
  have hW0 : 0 ≤ Parisi.Spatial.wordCost C n m := le_trans zero_le_one hW1
  have hP1 : (1:ℝ) ≤ (2:ℝ) ^ (4 * m) := one_le_pow₀ (by norm_num)
  have hPW : 1 ≤ (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m :=
    one_le_mul_of_one_le_of_one_le hP1 hW1
  rw [srWordCost_double C n m]
  have hS : |∑ j ∈ Finset.range (2 * m), f j / (j.factorial : ℝ)| ≤
      (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * u := by
    have h := srSum_bound C u n m f hf
    have hmul : (2 * (m:ℝ)) * (Parisi.Spatial.wordCost C n m * u) ≤
        (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * u := by
      have h2 : (2 * (m:ℝ)) * (Parisi.Spatial.wordCost C n m * u) ≤
          (2:ℝ) ^ (4 * m) * (Parisi.Spatial.wordCost C n m * u) :=
        mul_le_mul_of_nonneg_right (srTwo_mul_le m) (mul_nonneg hW0 hu)
      have h3 : (2:ℝ) ^ (4 * m) * (Parisi.Spatial.wordCost C n m * u) =
          (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * u := by ring
      linarith
    exact le_trans h hmul
  obtain ⟨hlo, hhi⟩ := abs_le.mp hS
  have hvPW : v ≤ (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * v :=
    le_mul_of_one_le_left hv hPW
  have hexp : (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * (u + v) =
      (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * u +
        (2:ℝ) ^ (4 * m) * Parisi.Spatial.wordCost C n m * v := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

end Parisi.SwapRemainder.Proofs
