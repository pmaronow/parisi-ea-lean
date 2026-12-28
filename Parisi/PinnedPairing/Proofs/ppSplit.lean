module
public import Parisi.PinnedPairing.Statements.Summation

namespace Parisi.PinnedPairing.Proofs

private theorem ppSplit_base_ge_one (d : Parisi.Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  have h1 : 1 ≤ d.val := by
    have := d.pos
    omega
  exact_mod_cast h1

private theorem ppSplit_floor_budget (d : Parisi.Dim) (m : ℕ) (D : ℝ)
    (hm : 4 ≤ m) (hD : 0 < D) :
    Parisi.Spatial.budget d D m * Parisi.ppFloor d m ≤ Real.rpow d.val (D - m) := by
  have hx : (1:ℝ) ≤ (d.val : ℝ) := ppSplit_base_ge_one d
  have hx0 : (0:ℝ) < (d.val : ℝ) := by linarith
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by linarith
  have hDm : D / (m:ℝ) ≤ D := div_le_self hD.le hm1
  have hexp : D / (m:ℝ) + -(m:ℝ) ≤ D - (m:ℝ) := by linarith
  have e : Parisi.Spatial.budget d D m * Parisi.ppFloor d m
      = Real.rpow (d.val : ℝ) (D / (m:ℝ) + -(m:ℝ)) := by
    unfold Parisi.Spatial.budget Parisi.ppFloor
    exact (Real.rpow_add hx0 _ _).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx hexp

public theorem ppSplit : Parisi.ppSplitStatement := by
  unfold Parisi.ppSplitStatement
  intro d m D w₀ g₀ hm hD
  have hfl := ppSplit_floor_budget d m D hm hD
  have e : Parisi.Spatial.budget d D m * (w₀ * g₀ + Parisi.ppFloor d m)
      = Parisi.Spatial.budget d D m * w₀ * g₀
        + Parisi.Spatial.budget d D m * Parisi.ppFloor d m := by
    ring
  rw [e]
  linarith [hfl]

end Parisi.PinnedPairing.Proofs
