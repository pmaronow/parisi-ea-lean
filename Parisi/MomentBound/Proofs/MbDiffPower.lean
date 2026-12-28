module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private theorem mbdp_two_le_aux (j : ℕ) : 2 * j + 1 ≤ 2 ^ (j + 1) ∧ 2 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ i ih =>
    have e : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
    rw [e]
    omega

private theorem mbdp_nat_const (j : ℕ) : (2 * j + 1) * 2 ^ (2 * j) ≤ 8 ^ (j + 1) := by
  have h1 := (mbdp_two_le_aux j).1
  calc (2 * j + 1) * 2 ^ (2 * j) ≤ 2 ^ (j + 1) * 2 ^ (2 * j) := Nat.mul_le_mul h1 (le_refl _)
    _ = 2 ^ (j + 1 + 2 * j) := (pow_add 2 (j + 1) (2 * j)).symm
    _ ≤ 2 ^ (3 * (j + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 ^ (j + 1) := by rw [pow_mul]; norm_num

private theorem mbdp_max_le (a b : ℝ) : max |a| |b| ≤ 2 * max |a| |a - b| := by
  have hb : |b| ≤ |a| + |a - b| := by
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (a - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    linarith
  have hx := le_max_left |a| |a - b|
  have hy := le_max_right |a| |a - b|
  have ha := abs_nonneg a
  apply max_le
  · linarith
  · linarith

private theorem mbdp_max_pow_le (a b : ℝ) (k : ℕ) :
    (max |a| |a - b|) ^ k ≤ |a| ^ k + |a - b| ^ k := by
  rcases le_total |a| |a - b| with h | h
  · rw [max_eq_right h]
    have := pow_nonneg (abs_nonneg a) k
    linarith
  · rw [max_eq_left h]
    have := pow_nonneg (abs_nonneg (a - b)) k
    linarith

private theorem mbdp_max_pow_bound (a b : ℝ) (k : ℕ) :
    (max |a| |b|) ^ k ≤ 2 ^ k * (|a| ^ k + |a - b| ^ k) := by
  have hnn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  calc (max |a| |b|) ^ k ≤ (2 * max |a| |a - b|) ^ k :=
        pow_le_pow_left₀ hnn (mbdp_max_le a b) k
    _ = 2 ^ k * (max |a| |a - b|) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (|a| ^ k + |a - b| ^ k) :=
        mul_le_mul_of_nonneg_left (mbdp_max_pow_le a b k) (by positivity)

public theorem MbDiffPower : Parisi.MbDiffPowerStatement := by
  unfold Parisi.MbDiffPowerStatement
  intro m hm a b
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have e2 : 2 * (j + 1) - 2 = 2 * j := by omega
  rw [e1, e2]
  have hA := abs_pow_sub_pow_le a b (2 * j + 1)
  have e3 : 2 * j + 1 - 1 = 2 * j := by omega
  rw [e3] at hA
  have hc : ((2 * j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j) ≤ (8 : ℝ) ^ (j + 1) := by
    exact_mod_cast mbdp_nat_const j
  calc |a ^ (2 * j + 1) - b ^ (2 * j + 1)|
      ≤ |a - b| * ((2 * j + 1 : ℕ) : ℝ) * (max |a| |b|) ^ (2 * j) := hA
    _ ≤ |a - b| * ((2 * j + 1 : ℕ) : ℝ) * (2 ^ (2 * j) * (|a| ^ (2 * j) + |a - b| ^ (2 * j))) :=
        mul_le_mul_of_nonneg_left (mbdp_max_pow_bound a b (2 * j)) (by positivity)
    _ = (((2 * j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * j)) * (|a - b| * (|a| ^ (2 * j) + |a - b| ^ (2 * j))) := by
        ring
    _ ≤ (8 : ℝ) ^ (j + 1) * (|a - b| * (|a| ^ (2 * j) + |a - b| ^ (2 * j))) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 8 ^ (j + 1) * |a - b| * (|a| ^ (2 * j) + |a - b| ^ (2 * j)) := by ring

end Parisi.MomentBound.Proofs
