module
public import Parisi.Geometry.Statements.Paths

namespace Parisi.Geometry.Proofs

private theorem geoCons_walk {V : Type} (D : V → V → ℕ) (x z y : V) (n : ℕ)
    (hxz : D x z = 1) (h : Parisi.shortSteps D z y n) :
    Parisi.shortSteps D x y (n + 1) := by
  obtain ⟨p, hp0, hpn, hedge⟩ := h
  refine ⟨fun k => match k with | 0 => x | j + 1 => p j, rfl, ?_, ?_⟩
  · exact hpn
  · intro i hi
    cases i with
    | zero =>
      have h0 : p 0 = z := hp0
      show D x (p 0) = 1
      rw [h0]
      exact hxz
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      exact hedge k hk

public theorem GeoCons : Parisi.GeoConsStatement := by
  intro V D x z y n hxz h
  exact geoCons_walk D x z y n hxz h

end Parisi.Geometry.Proofs
