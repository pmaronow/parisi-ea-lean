module
public import Parisi.PinSeries.Statements.Common
import Mathlib.Data.Nat.Choose.Bounds

namespace Parisi.PinSeries.Proofs

private lemma choose_core (m k : ℕ) : (m + k).choose k ≤ (k + 1) ^ m := by
  have h1 : (m + k).choose k = (m + k).choose m :=
    (Nat.choose_symm_add (a := m) (b := k)).symm
  have h2 : (k + m).choose m ≤ (k + 1) ^ m := Nat.choose_add_le_add_one_pow k m
  rw [Nat.add_comm k m] at h2
  rw [h1]
  exact h2

public theorem PsBinBound : Parisi.PsBinBoundStatement := by
  intro n k hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hidx : m + 1 + k - 1 = m + k := by omega
  show ((m + 1 + k - 1).choose k : ℝ) ≤ (1 + (k : ℝ)) ^ (m + 1 - 1)
  rw [hidx, Nat.add_sub_cancel]
  have hN : (m + k).choose k ≤ (k + 1) ^ m := choose_core m k
  calc ((m + k).choose k : ℝ) ≤ (((k + 1) ^ m : ℕ) : ℝ) := by exact_mod_cast hN
    _ = (1 + (k : ℝ)) ^ m := by push_cast; ring

end Parisi.PinSeries.Proofs
