module
public import Parisi.UniformLimits.Statements.BoundedSides

namespace Parisi.UniformLimits.Proofs

private theorem side_val_le_floor (c : ℝ) (L : Side) (hL : (L.val : ℝ) ≤ c) :
    L.val ≤ ⌊c⌋₊ :=
  Nat.le_floor hL

private theorem sides_le_floor_finite (c : ℝ) :
    {L : Side | L.val ≤ ⌊c⌋₊}.Finite :=
  (Set.finite_le_nat ⌊c⌋₊).preimage Subtype.val_injective.injOn

public theorem uniformLimitsFiniteImage : Parisi.uniformLimitsFiniteImageStatement := by
  intro g c
  apply ((sides_le_floor_finite c).image g).subset
  rintro v ⟨L, hL, rfl⟩
  exact ⟨L, side_val_le_floor c L hL, rfl⟩

end Parisi.UniformLimits.Proofs
