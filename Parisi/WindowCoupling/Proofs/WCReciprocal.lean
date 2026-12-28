module
public import Parisi.WindowCoupling.Statements.Cutoff

namespace Parisi.WindowCoupling.Proofs

public theorem WCReciprocal : Parisi.WCReciprocalStatement := by
  unfold Parisi.WCReciprocalStatement
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ / 4))
  have hδ4 : (0 : ℝ) < δ / 4 := by positivity
  have hpos : (0 : ℝ) < 1 / (δ / 4) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans hpos hN
  have hN0 : 0 < N := Nat.cast_pos.mp hNpos
  have hsmall : 1 / (N : ℝ) < δ / 4 := by
    have h1 : 1 / (N : ℝ) < 1 / (1 / (δ / 4)) := one_div_lt_one_div_of_lt hpos hN
    rwa [one_div_one_div] at h1
  refine ⟨N, hN0, fun n d hn hd => ?_⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hdR : (N : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h2d : (N : ℝ) ≤ 2 * (d : ℝ) := by linarith
  have hn1 : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hnR
  have hd1 : 1 / (2 * (d : ℝ)) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos h2d
  constructor
  · positivity
  · linarith

end Parisi.WindowCoupling.Proofs
