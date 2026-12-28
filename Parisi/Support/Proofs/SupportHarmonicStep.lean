module
public import Parisi.Support.Statements.Harmonic

namespace Parisi.Support.Proofs

public theorem SupportHarmonicStep : Parisi.SupportHarmonicStepStatement := by
  intro i p α a b hp hα hαa h
  have hd : ((2 * (i + 1) + 1 : ℕ) : ℝ) = 2 * ((i : ℝ) + 1) + 1 := by
    push_cast
    ring
  rw [hd] at h
  have hpα : 0 ≤ p * α := mul_nonneg hp.le hα
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hn : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hab : 0 ≤ a - b := by
    rcases lt_or_ge (a - b) 0 with hneg | hnn
    · exfalso
      have hneg' : (2 * ((i : ℝ) + 1) + 1) * (a - b) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hneg
      have hpa : p * α ≤ p * a := mul_le_mul_of_nonneg_left hαa hp.le
      linarith
    · exact hnn
  have e : p * α / 3 * (1 / ((i : ℝ) + 1)) = (p * α) / (3 * ((i : ℝ) + 1)) := by
    rw [div_mul_div_comm, mul_one]
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hi hab]

end Parisi.Support.Proofs
