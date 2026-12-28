module
public import Parisi.Susceptibility.Statements.Cube

namespace Parisi.Susceptibility.Proofs

private theorem chiNear_one_le {V : Type} {D : V → V → ℕ} (hD : Parisi.GraphDistance D)
    {x y : V} (hne : y ≠ x) : 1 ≤ D x y := by
  unfold Parisi.GraphDistance at hD
  apply Nat.one_le_iff_ne_zero.mpr
  intro h0
  exact hne ((hD.1 x y).mp h0).symm

private theorem chiNear_real_le {D m : ℕ} {R : ℝ} (h : D ≤ m) (hR : (m : ℝ) ≤ R) :
    (D : ℝ) ≤ R :=
  le_trans (Nat.cast_le.mpr h) hR

public theorem chiNear : Parisi.chiNearStatement := by
  unfold Parisi.chiNearStatement
  intro V D hD d r R hR x y hne hle
  unfold Parisi.Main.Near
  refine ⟨chiNear_one_le hD hne, ?_⟩
  apply chiNear_real_le hle
  rw [Nat.cast_mul]
  exact hR

end Parisi.Susceptibility.Proofs
