module
public import Parisi.PinSeries.Statements.Growth

namespace Parisi.PinSeries.Proofs

public theorem PsGBudget : Parisi.PsGBudgetStatement := by
  intro A M hA hM
  have hA' : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  refine ⟨(A:ℝ) * M, mul_pos (by linarith) hM, ?_⟩
  intro d m b n hreg
  unfold Parisi.Spatial.regime at hreg
  obtain ⟨-, hm, -, hlog, -, -⟩ := hreg
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith
  have hd : (0:ℝ) < (d.val:ℝ) := Nat.cast_pos.mpr d.pos
  have h1 : M * (m:ℝ)^20 ≤ M * ((A:ℝ) * Real.log (d.val:ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hM.le
  have key : M * (m:ℝ)^19 * (m:ℝ) ≤ Real.log (d.val:ℝ) * ((A:ℝ) * M) := by
    calc M * (m:ℝ)^19 * (m:ℝ) = M * (m:ℝ)^20 := by ring
      _ ≤ M * ((A:ℝ) * Real.log (d.val:ℝ)) := h1
      _ = Real.log (d.val:ℝ) * ((A:ℝ) * M) := by ring
  have hb : Real.rpow (d.val:ℝ) (((A:ℝ) * M) / (m:ℝ)) =
      Real.exp (Real.log (d.val:ℝ) * (((A:ℝ) * M) / (m:ℝ))) :=
    Real.rpow_def_of_pos hd _
  unfold Parisi.Spatial.budget
  rw [hb]
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc, le_div_iff₀ hmpos]
  exact key
