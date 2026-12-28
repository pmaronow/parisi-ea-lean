module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

private theorem card_spin_set {d : Dim} {L : Side} (W : Finset (Torus d L)) :
    Fintype.card (Spin W) = 2 ^ W.card := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem card_reference_spins {d : Dim} {L : Side} (m : ℕ) (W : Finset (Torus d L)) :
    Fintype.card (Fin m → Spin W) = 2 ^ (m * W.card) := by
  rw [Fintype.card_pi_const, card_spin_set, ← pow_mul, Nat.mul_comm]

private theorem card_sgMasks {d : Dim} {L : Side} (m : ℕ) (W : Finset (Torus d L)) :
    (sgMasks m W).card = 2 ^ (m * W.card) := by
  unfold sgMasks
  rw [Fintype.card_piFinset_const, Finset.card_powerset, ← pow_mul, Nat.mul_comm]

public theorem sgCounts : Parisi.sgCountsStatement := by
  unfold Parisi.sgCountsStatement
  intro d L m W
  exact ⟨card_reference_spins m W, card_sgMasks m W⟩

end Parisi.StarGeometry.Proofs
