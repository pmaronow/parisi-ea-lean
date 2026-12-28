module
public import Parisi.Susceptibility.Statements.Torus

namespace Parisi.Susceptibility.Proofs

private lemma side_cast_ge_three (L : Parisi.Side) : (3 : ℝ) ≤ (L.val : ℝ) := by
  have h : 3 ≤ L.val := L.property
  exact_mod_cast h

private lemma three_pow_le_side_pow (d : ℕ) (L : Parisi.Side) :
    (3 : ℝ) ^ d ≤ (L.val : ℝ) ^ d :=
  pow_le_pow_left₀ (by norm_num) (side_cast_ge_three L) d

private lemma side_pow_pos (d : ℕ) (L : Parisi.Side) : 0 < (L.val : ℝ) ^ d := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  exact pow_pos (lt_of_lt_of_le h3 (side_cast_ge_three L)) d

public theorem chiTorusSize : Parisi.chiTorusSizeStatement := by
  unfold Parisi.chiTorusSizeStatement
  intro d L h
  have hc : (Fintype.card (Parisi.Torus d L) : ℝ) = (L.val : ℝ) ^ d.val := by
    rw [h, Nat.cast_pow]
  exact ⟨hc, side_pow_pos d.val L, three_pow_le_side_pow d.val L⟩

end Parisi.Susceptibility.Proofs
