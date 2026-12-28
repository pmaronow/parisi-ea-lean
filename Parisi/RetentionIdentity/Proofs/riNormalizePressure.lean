module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

private theorem pressure_arith (n D C L g t S : ℝ) (hn : 0 < n)
    (hL : L ≤ C) (hC : C ≤ L + g / 2) (hlo : n * C ≤ D) (hhi : D ≤ n * C + t / 4 * S) :
    L ≤ D / n ∧ D / n ≤ L + g / 2 + t / 4 * (S / n) := by
  have hn0 : n ≠ 0 := hn.ne'
  constructor
  · rw [le_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_right hL hn.le]
  · rw [div_le_iff₀ hn]
    have hS : t / 4 * (S / n) * n = t / 4 * S := by
      field_simp
    have hC' : n * C ≤ n * (L + g / 2) := mul_le_mul_of_nonneg_left hC hn.le
    nlinarith [hS]

public theorem riNormalizePressure : Parisi.riNormalizePressureStatement := by
  intro hInd hBase p V _ _ _ K hK
  obtain ⟨hlo, hhi⟩ := hInd p V K hK
  obtain ⟨_, _, hL, hC⟩ := hBase p
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact pressure_arith (Fintype.card V : ℝ) (Parisi.riD p K) (Parisi.riC p) (Real.log 2)
    p.γ p.t (∑ i, Parisi.Local.row K i) hn hL hC hlo hhi

end Parisi.RetentionIdentity.Proofs
