module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private lemma srCosts_real (t D C H s : ℝ) (m : ℕ) (ht : 0 < t) (hD : 0 < D)
    (hC : 384 * (1 + t) * (1 + D) ≤ C) (hs : 1 ≤ s) (hH0 : 0 ≤ H) (hH : H ≤ 4 * s)
    (hm : 1 ≤ m) :
    (∀ j < 2 * m, (6 * t * H ^ 2) ^ j * 4 ^ j ≤ (C * s) ^ (4 * m)) ∧
      (6 * t * H ^ 2) ^ (2 * m) * D ≤ (C * s) ^ (4 * m) := by
  have ht0 : 0 ≤ t := ht.le
  have hD0 : 0 ≤ D := hD.le
  have htD : 0 ≤ t * D := mul_nonneg ht0 hD0
  have hC1 : 1 ≤ C := by nlinarith
  have hCt : 384 * t ≤ C := by nlinarith
  have hC2 : 96 * t * (1 + D) ≤ C := by nlinarith
  have hC3 : 96 * t * (1 + D) ≤ C ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C) (by linarith : (0:ℝ) ≤ C - 1)]
  have hC4 : 384 * t ≤ C ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C) (by linarith : (0:ℝ) ≤ C - 1)]
  have hCs : 1 ≤ C * s := by nlinarith
  have hZ1 : 1 ≤ (C * s) ^ 2 := one_le_pow₀ hCs
  have hKpos : 0 ≤ 6 * t * H ^ 2 :=
    mul_nonneg (by linarith : (0:ℝ) ≤ 6 * t) (sq_nonneg H)
  have h16 : H ^ 2 ≤ 16 * s ^ 2 := by
    have h := pow_le_pow_left₀ hH0 hH 2
    nlinarith [h]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hsq : (C * s) ^ 2 = C ^ 2 * s ^ 2 := by ring
  have hZK : 4 * (6 * t * H ^ 2) ≤ (C * s) ^ 2 := by
    rw [hsq]
    have h1 : (24 * t) * H ^ 2 ≤ (24 * t) * (16 * s ^ 2) :=
      mul_le_mul_of_nonneg_left h16 (by linarith : (0:ℝ) ≤ 24 * t)
    have h2 : (384 * t) * s ^ 2 ≤ C ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right hC4 hs2
    nlinarith [h1, h2]
  have hKD : 6 * t * H ^ 2 * (1 + D) ≤ (C * s) ^ 2 := by
    rw [hsq]
    have f1 : 6 * t * H ^ 2 * (1 + D) ≤ 6 * t * (16 * s ^ 2) * (1 + D) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h16 (by linarith : (0:ℝ) ≤ 6 * t))
        (by linarith : (0:ℝ) ≤ 1 + D)
    have f2 : (96 * t * (1 + D)) * s ^ 2 ≤ C ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right hC3 hs2
    nlinarith [f1, f2]
  have hw : (C * s) ^ (4 * m) = ((C * s) ^ 2) ^ (2 * m) := by
    rw [← pow_mul, show 2 * (2 * m) = 4 * m by ring]
  rw [hw]
  refine ⟨fun j hj => ?_, ?_⟩
  · have e : (6 * t * H ^ 2) ^ j * 4 ^ j = (4 * (6 * t * H ^ 2)) ^ j := by
      rw [mul_pow 4 (6 * t * H ^ 2) j]
      exact mul_comm _ _
    rw [e]
    calc (4 * (6 * t * H ^ 2)) ^ j ≤ ((C * s) ^ 2) ^ j :=
          pow_le_pow_left₀ (by linarith) hZK j
      _ ≤ ((C * s) ^ 2) ^ (2 * m) := pow_le_pow_right₀ hZ1 (by omega)
  · have hK2 : 0 ≤ (6 * t * H ^ 2) ^ (2 * m) := pow_nonneg hKpos _
    have q1 : D ≤ (1 + D) ^ (2 * m) := by
      have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 1 + D by linarith) (show 1 ≤ 2 * m by omega)
      rw [pow_one] at h
      linarith
    have q2 : (6 * t * H ^ 2) ^ (2 * m) * D ≤ (6 * t * H ^ 2) ^ (2 * m) * (1 + D) ^ (2 * m) :=
      mul_le_mul_of_nonneg_left q1 hK2
    have q3 : (6 * t * H ^ 2) ^ (2 * m) * (1 + D) ^ (2 * m) =
        (6 * t * H ^ 2 * (1 + D)) ^ (2 * m) :=
      (mul_pow _ _ _).symm
    have hKD0 : 0 ≤ 6 * t * H ^ 2 * (1 + D) :=
      mul_nonneg hKpos (by linarith : (0:ℝ) ≤ 1 + D)
    have q4 : (6 * t * H ^ 2 * (1 + D)) ^ (2 * m) ≤ ((C * s) ^ 2) ^ (2 * m) :=
      pow_le_pow_left₀ hKD0 hKD (2 * m)
    exact q2.trans (q3.le.trans q4)

public theorem SRScoreCosts : Parisi.SRScoreCostsStatement := by
  intro t D ht hD
  have ht0 : 0 ≤ t := ht.le
  have hD0 : 0 ≤ D := hD.le
  refine ⟨384 * (1 + t) * (1 + D), by nlinarith [mul_nonneg ht0 hD0], ?_⟩
  intro n m hn hm
  dsimp only
  unfold Parisi.Spatial.wordCost
  have hs : (1:ℝ) ≤ ((n + m : ℕ) : ℝ) := by
    have h : 1 ≤ n + m := by omega
    exact_mod_cast h
  have hH0 : (0:ℝ) ≤ ((n + 4 * m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hH : ((n + 4 * m : ℕ) : ℝ) ≤ 4 * ((n + m : ℕ) : ℝ) := by
    push_cast
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  exact srCosts_real t D (384 * (1 + t) * (1 + D)) ((n + 4 * m : ℕ) : ℝ) ((n + m : ℕ) : ℝ)
    m ht hD le_rfl hs hH0 hH (by omega)

end Parisi.SwapRemainder.Proofs
