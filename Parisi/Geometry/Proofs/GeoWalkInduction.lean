module
public import Parisi.Geometry.Statements.Paths

namespace Parisi.Geometry.Proofs

private theorem geoWalkAux {V : Type} (D : V → V → ℕ)
    (hz : ∀ x y, D x y = 0 ↔ x = y) (hd : Parisi.geoDescent D)
    (hp : ∀ (x z y : V) (n : ℕ), D x z = 1 → Parisi.shortSteps D z y n →
      Parisi.shortSteps D x y (n + 1)) :
    ∀ (n : ℕ) (x y : V), D x y = n → Parisi.shortSteps D x y n := by
  intro n
  induction n with
  | zero =>
    intro x y h
    have hxy : x = y := (hz x y).1 h
    refine ⟨fun _ => x, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact hxy
  | succ n ih =>
    intro x y h
    have hne : x ≠ y := by
      intro hxy
      have h0 : D x y = 0 := (hz x y).2 hxy
      omega
    obtain ⟨z, hxz, hdist⟩ := hd x y hne
    have hzy : D z y = n := by omega
    exact hp x z y n hxz (ih z y hzy)

public theorem GeoWalkInduction : Parisi.GeoWalkInductionStatement := by
  intro V D hz hd hp x y
  exact geoWalkAux D hz hd hp (D x y) x y rfl

end Parisi.Geometry.Proofs
