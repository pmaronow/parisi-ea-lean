module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private theorem torus_card_real (d : Dim) (L : Side) :
    ((Fintype.card (Torus d L) : ℕ) : ℝ) = ((L.val : ℕ) : ℝ) ^ (d.val : ℕ) := by
  have h1 : Fintype.card (Torus d L) =
      Fintype.card (ZMod L.val) ^ Fintype.card (Axis d) := Fintype.card_fun
  have h2 : Fintype.card (Axis d) = (d.val : ℕ) := Fintype.card_fin _
  rw [h1, ZMod.card, h2, Nat.cast_pow]

public theorem TSPower : Parisi.TSPowerStatement := by
  intro d L h a ha hal
  rw [torus_card_real d L]
  refine le_trans (pow_le_pow_left₀ ha hal _) (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

end Parisi.TorusSpectrum.Proofs
