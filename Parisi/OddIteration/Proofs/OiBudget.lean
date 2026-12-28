module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

private theorem dim_pos (d : Parisi.Dim) : (0:ℝ) < (d.val : ℝ) := by
  exact_mod_cast d.pos

private theorem one_le_dim (d : Parisi.Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

private theorem one_le_budget (d : Parisi.Dim) (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    1 ≤ Parisi.Spatial.budget d x m := by
  unfold Parisi.Spatial.budget
  exact Real.one_le_rpow (one_le_dim d) (div_nonneg hx (Nat.cast_nonneg m))

private theorem budget_mono (d : Parisi.Dim) (x y : ℝ) (h : x ≤ y) (m : ℕ) :
    Parisi.Spatial.budget d x m ≤ Parisi.Spatial.budget d y m := by
  unfold Parisi.Spatial.budget
  have hx : x / (m : ℝ) ≤ y / (m : ℝ) := by
    gcongr
  exact Real.rpow_le_rpow_of_exponent_le (one_le_dim d) hx

private theorem budget_mul_eq (d : Parisi.Dim) (X Y : ℝ) (m : ℕ) :
    Parisi.Spatial.budget d X m * Parisi.Spatial.budget d Y m =
      Parisi.Spatial.budget d (X + Y) m := by
  change ((d.val : ℝ)) ^ (X / (m : ℝ)) * ((d.val : ℝ)) ^ (Y / (m : ℝ)) =
    ((d.val : ℝ)) ^ ((X + Y) / (m : ℝ))
  rw [← Real.rpow_add (dim_pos d), add_div]

public theorem OiBudget : Parisi.oiBudgetStatement := by
  intro d C D P A m _ hD hP _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_le_budget d (D + P) (by linarith) m
  · exact budget_mono d D (D + P) (by linarith) m
  · exact budget_mono d P (D + P) (by linarith) m
  · exact budget_mul_eq d (Parisi.oiPinExp C A) (D + P) m

end Parisi.OddIteration.Proofs
