module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

private lemma budget_le_dim (d : Dim) (m : ℕ) (C : ℝ) (hm : 0 < (m : ℝ))
    (hCm : C ≤ (m : ℝ)) :
    Parisi.Spatial.budget d C m ≤ (d.val : ℝ) := by
  have hx1 : (1 : ℝ) ≤ (d.val : ℝ) := by
    have h : 1 ≤ d.val := d.pos
    exact_mod_cast h
  have hexp : C / (m : ℝ) ≤ 1 := (div_le_one hm).mpr hCm
  calc Parisi.Spatial.budget d C m = (d.val : ℝ) ^ (C / (m : ℝ)) := rfl
    _ ≤ (d.val : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
    _ = (d.val : ℝ) := Real.rpow_one _

private lemma budget_ge_128 (d : Dim) (m : ℕ) (C : ℝ) (hm : 0 < (m : ℝ))
    (hlog : (m : ℝ) ≤ Real.log (d.val : ℝ) / 2) (hC : 128 ≤ C) :
    128 ≤ Parisi.Spatial.budget d C m := by
  have hx0 : (0 : ℝ) < (d.val : ℝ) := by
    have h : 1 ≤ d.val := d.pos
    have h' : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h
    linarith
  have hexp0 : 0 ≤ C / (m : ℝ) := div_nonneg (by linarith) hm.le
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm
  have hlog2 : 2 * (m : ℝ) ≤ Real.log (d.val : ℝ) := by linarith
  have hy : 2 * C ≤ Real.log (d.val : ℝ) * (C / (m : ℝ)) := by
    have h1 : 2 * (m : ℝ) * (C / (m : ℝ)) ≤ Real.log (d.val : ℝ) * (C / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog2 hexp0
    have h2 : 2 * (m : ℝ) * (C / (m : ℝ)) = 2 * C := by
      field_simp
    linarith
  have hrpow : Parisi.Spatial.budget d C m
      = Real.exp (Real.log (d.val : ℝ) * (C / (m : ℝ))) :=
    Real.rpow_def_of_pos hx0 _
  have h3 := Real.add_one_le_exp (Real.log (d.val : ℝ) * (C / (m : ℝ)))
  rw [hrpow]
  linarith

public theorem gcBudgetRange : Parisi.gcBudgetRangeStatement := by
  intro d m C hm4 hlog hC128 hCm
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨budget_ge_128 d m C hm hlog hC128, budget_le_dim d m C hm hCm⟩

end Parisi.GrowingComparison.Proofs
