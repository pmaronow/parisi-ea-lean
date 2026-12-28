module
public import Parisi.PinSeries.Statements.Expansion
public import Mathlib.Analysis.SpecificLimits.Normed

namespace Parisi.PinSeries.Proofs

private lemma psEBinomial_bin_eq (n k : ℕ) (hn : 1 ≤ n) :
    Parisi.Spatial.bin n k = (((k + (n - 1)).choose (n - 1) : ℕ) : ℝ) := by
  unfold Parisi.Spatial.bin
  rw [show n + k - 1 = k + (n - 1) by omega, Nat.choose_symm_add]

private lemma psEBinomial_main (n : ℕ) (a c : ℝ) (hn : 1 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1) :
    HasSum (fun k => Parisi.Spatial.bin n k * ((1 - a) ^ k * (a ^ n * c))) c := by
  have hr : ‖(1 - a : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (n - 1) hr).mul_right (a ^ n * c)
  have hval : 1 / (1 - (1 - a)) ^ (n - 1 + 1) * (a ^ n * c) = c := by
    rw [sub_sub_cancel, Nat.sub_add_cancel hn, one_div,
      inv_mul_cancel_left₀ (pow_ne_zero n ha.ne') c]
  rw [hval] at h
  have hf : (fun k => Parisi.Spatial.bin n k * ((1 - a) ^ k * (a ^ n * c))) =
      (fun k => (((k + (n - 1)).choose (n - 1) : ℕ) : ℝ) * (1 - a) ^ k * (a ^ n * c)) := by
    funext k
    rw [psEBinomial_bin_eq n k hn]
    ring
  rw [hf]
  exact h

public theorem PsEBinomial : Parisi.PsEBinomialStatement := by
  intro n a c hn ha ha1
  exact psEBinomial_main n a c hn ha ha1

end Parisi.PinSeries.Proofs
