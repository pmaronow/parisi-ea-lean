module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

private lemma mbYoung_recip_pow (B : ℝ) (m : ℕ) (hm : m ≠ 0) (hB : 0 ≤ B) :
    (B ^ m) ^ (1 / (m : ℝ)) = B := by
  rw [one_div]
  exact Real.pow_rpow_inv_natCast hB hm

private lemma mbYoung_split (x : ℝ) (m : ℕ) (hm : 4 ≤ m) (hx : 0 ≤ x) :
    x ^ (1 / (m : ℝ)) * x ^ (1 - 1 / (m : ℝ)) = x := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hr : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hr1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hm1
  have hq : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by linarith
  rw [← Real.rpow_add_of_nonneg hx hr hq]
  have hsum : 1 / (m : ℝ) + (1 - 1 / (m : ℝ)) = 1 := by ring
  rw [hsum, Real.rpow_one]

public theorem MbYoung : Parisi.MbYoungStatement := by
  unfold Parisi.MbYoungStatement
  intro m M B hm hM hB
  show B * M ^ (1 - 1 / (m : ℝ)) ≤ M + B ^ m
  have hm0 : m ≠ 0 := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hr : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hr1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hm1
  have hq : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by linarith
  have hBm : 0 ≤ B ^ m := pow_nonneg hB m
  rcases le_total M (B ^ m) with h | h
  ·
    have h1 : M ^ (1 - 1 / (m : ℝ)) ≤ (B ^ m) ^ (1 - 1 / (m : ℝ)) :=
      Real.rpow_le_rpow hM h hq
    have h2 : B * (B ^ m) ^ (1 - 1 / (m : ℝ)) = B ^ m := by
      have h4 := mbYoung_split (B ^ m) m hm hBm
      rw [mbYoung_recip_pow B m hm0 hB] at h4
      exact h4
    have h3 : B * M ^ (1 - 1 / (m : ℝ)) ≤ B * (B ^ m) ^ (1 - 1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hB
    linarith
  ·
    have h1 : B ≤ M ^ (1 / (m : ℝ)) := by
      have h4 := Real.rpow_le_rpow hBm h hr
      rw [mbYoung_recip_pow B m hm0 hB] at h4
      exact h4
    have h2 : B * M ^ (1 - 1 / (m : ℝ)) ≤ M ^ (1 / (m : ℝ)) * M ^ (1 - 1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hM _)
    have h3 := mbYoung_split M m hm hM
    linarith

end Parisi.MomentBound.Proofs
