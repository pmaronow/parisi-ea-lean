module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

private theorem caSquareArith_identity (n m : ℕ) (A B : ℝ) :
    (B + (A-B)/n) - 2 * (B + (A-B)/m) + (B + (A-B)/m) =
      (1/(n : ℝ) - 1/(m : ℝ)) * (A-B) := by
  ring

private theorem caSquareArith_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (A B K : ℝ) (hAK : A ≤ K) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    (1/(n : ℝ) - 1/(m : ℝ)) * (A-B) ≤ K/n := by
  have hnR : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnmR : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
  have hD : 0 ≤ 1/(n:ℝ) - 1/(m:ℝ) := by
    have h := one_div_le_one_div_of_le hnR hnmR
    linarith
  have hb : 0 ≤ 1/(m:ℝ) := by
    have hmR : (0:ℝ) < (m:ℝ) := lt_of_lt_of_le hnR hnmR
    positivity
  have h1 : A - B ≤ K := by linarith
  have h2 : (1/(n:ℝ) - 1/(m:ℝ)) * (A-B) ≤ (1/(n:ℝ) - 1/(m:ℝ)) * K :=
    mul_le_mul_of_nonneg_left h1 hD
  have h3 : (1/(n:ℝ) - 1/(m:ℝ)) * K ≤ (1/(n:ℝ)) * K := by
    have hbK : 0 ≤ (1/(m:ℝ)) * K := mul_nonneg hb hK
    rw [sub_mul]
    linarith
  have h4 : K/(n:ℝ) = (1/(n:ℝ)) * K := by ring
  rw [h4]
  linarith

public theorem caSquareArith : Parisi.caSquareArithStatement := by
  intro n m hn hnm A B K hAK hB hK
  exact ⟨caSquareArith_identity n m A B, caSquareArith_bound n m hn hnm A B K hAK hB hK⟩

end Parisi.CavityApproximation.Proofs
