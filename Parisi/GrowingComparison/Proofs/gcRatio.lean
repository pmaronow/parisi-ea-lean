module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

private theorem gc_dim_one_le (d : Parisi.Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  exact_mod_cast d.pos

private theorem gc_dim_pos (d : Parisi.Dim) : (0 : ℝ) < (d.val : ℝ) :=
  lt_of_lt_of_le one_pos (gc_dim_one_le d)

private theorem gc_split (d : Parisi.Dim) (D : ℝ) (m : ℕ) :
    Real.rpow (d.val : ℝ) (-1 + D / (m : ℝ))
      = Real.rpow (d.val : ℝ) (D / (m : ℝ)) * (d.val : ℝ)⁻¹ := by
  have h1 : Real.rpow (d.val : ℝ) (D / (m : ℝ) + (-1))
      = Real.rpow (d.val : ℝ) (D / (m : ℝ)) * Real.rpow (d.val : ℝ) (-1) :=
    Real.rpow_add (gc_dim_pos d) _ _
  have h2 : Real.rpow (d.val : ℝ) (-1) = (d.val : ℝ)⁻¹ := Real.rpow_neg_one _
  rw [show (-1 + D / (m : ℝ)) = D / (m : ℝ) + (-1) by ring, h1, h2]

private theorem gc_le_one (d : Parisi.Dim) (D C : ℝ) (m : ℕ) (hCD : D + 2 ≤ C)
    (hb : Real.rpow (d.val : ℝ) (C / (m : ℝ)) ≤ (d.val : ℝ)) :
    Real.rpow (d.val : ℝ) (-1 + D / (m : ℝ)) ≤ 1 := by
  rcases eq_or_lt_of_le (gc_dim_one_le d) with h1 | h1
  ·
    exact le_of_eq (by rw [← h1]; exact Real.one_rpow _)
  · apply Real.rpow_le_one_of_one_le_of_nonpos (gc_dim_one_le d)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num
    · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hr : Real.rpow (d.val : ℝ) 1 = (d.val : ℝ) := Real.rpow_one _
      have hb' : Real.rpow (d.val : ℝ) (C / (m : ℝ)) ≤ Real.rpow (d.val : ℝ) 1 := by
        rw [hr]
        exact hb
      have hC1 : C / (m : ℝ) ≤ 1 := (Real.rpow_le_rpow_left_iff h1).mp hb'
      have hCm : C ≤ (m : ℝ) := (div_le_one₀ hmR).mp hC1
      have hDm : D / (m : ℝ) ≤ 1 := (div_le_one₀ hmR).mpr (by linarith)
      linarith

public theorem gcRatio : Parisi.gcRatioStatement := by
  unfold Parisi.gcRatioStatement
  intro d m C D hCD hb
  unfold Parisi.Spatial.budget at hb ⊢
  have hdpos : (0 : ℝ) < (d.val : ℝ) := gc_dim_pos d
  have hdnn : (0 : ℝ) ≤ (d.val : ℝ)⁻¹ := inv_nonneg.mpr hdpos.le
  have hDC : D / (m : ℝ) ≤ C / (m : ℝ) := by
    have hDC' : D ≤ C := by linarith
    gcongr
  refine ⟨Real.rpow_nonneg hdpos.le _, gc_le_one d D C m hCD hb, ?_⟩
  rw [gc_split d D m]
  have hmono : Real.rpow (d.val : ℝ) (D / (m : ℝ)) ≤ Real.rpow (d.val : ℝ) (C / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (gc_dim_one_le d) hDC
  exact mul_le_mul_of_nonneg_right hmono hdnn

end Parisi.GrowingComparison.Proofs
