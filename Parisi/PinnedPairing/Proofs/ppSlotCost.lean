module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

private lemma slot_nat_bound (A m b n v P : ℕ) (hm : 1 ≤ m)
    (hn : n ≤ A*m^4) (hv : v ≤ A*m^4) (hb : b ≤ A*m^8) (hP : 3*A ≤ P) :
    n + v + b ≤ P * m^8 := by
  have h4 : m^4 ≤ m^8 := Nat.pow_le_pow_right hm (by norm_num)
  have h1 : A*m^4 ≤ A*m^8 := Nat.mul_le_mul_left A h4
  have h2 : 3*A*m^8 ≤ P*m^8 := Nat.mul_le_mul_right (m^8) hP
  have h3 : 3*A*m^8 = A*m^8 + A*m^8 + A*m^8 := by ring
  omega

private lemma slot_base_one (P m k : ℕ) (hP : 1 ≤ P) (hm : 1 ≤ m) :
    (1:ℝ) ≤ (k:ℝ) + (P:ℝ) * (m:ℝ)^8 := by
  have hP1 : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm8 : (1:ℝ) ≤ (m:ℝ)^8 := one_le_pow₀ hm1
  have hPm : (1:ℝ) ≤ (P:ℝ) * (m:ℝ)^8 := one_le_mul_of_one_le_of_one_le hP1 hm8
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  linarith

public theorem ppSlotCost : Parisi.ppSlotCostStatement := by
  unfold Parisi.ppSlotCostStatement
  intro d A m b n v R k C hext
  obtain ⟨hreg, hv1, hvA, _⟩ := hext
  obtain ⟨hA, hm4, hn1, _, hnA, hbA⟩ := hreg
  have hm1 : 1 ≤ m := by omega
  have hP3 : 3*A ≤ Parisi.ppLarge A C := by
    unfold Parisi.ppLarge
    omega
  have hP1 : 1 ≤ Parisi.ppLarge A C := by
    omega
  have hsum : n + v + b ≤ Parisi.ppLarge A C * m^8 :=
    slot_nat_bound A m b n v (Parisi.ppLarge A C) hm1 hnA hvA hbA hP3
  constructor
  · have hnat : n + k + (v + b) ≤ k + Parisi.ppLarge A C * m^8 := by
      omega
    exact_mod_cast hnat
  · unfold Parisi.ppPoly
    exact one_le_pow₀ (slot_base_one (Parisi.ppLarge A C) m k hP1 hm1)

end Parisi.PinnedPairing.Proofs
