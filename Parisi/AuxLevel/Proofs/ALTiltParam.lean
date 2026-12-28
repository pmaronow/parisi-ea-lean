module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

private theorem levels_eq_depth_succ (d : Dim) :
    Parisi.Spatial.levels d = Parisi.Spatial.depth d + 1 := rfl

private theorem succ_lt_levels {d : Dim} {n : ℕ} (hn : n < Parisi.Spatial.depth d) :
    n + 1 < Parisi.Spatial.levels d := by
  rw [levels_eq_depth_succ]
  omega

private theorem cast_succ_lt_levels {d : Dim} {n : ℕ} (hn : n < Parisi.Spatial.depth d) :
    ((n + 1 : ℕ) : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
  exact_mod_cast succ_lt_levels hn

private theorem levels_pos_real (d : Dim) : (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
  have h : 0 < Parisi.Spatial.levels d := by
    rw [levels_eq_depth_succ]
    exact Nat.succ_pos _
  exact_mod_cast h

public theorem ALTiltParam : Parisi.ALTiltParamStatement := by
  intro d n hn
  have hlt : ((n + 1 : ℕ) : ℝ) < (Parisi.Spatial.levels d : ℝ) := cast_succ_lt_levels hn
  have hpos : (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) := levels_pos_real d
  have hnum : (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) - ((n + 1 : ℕ) : ℝ) := sub_pos.mpr hlt
  have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : (Parisi.Spatial.levels d : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ (Parisi.Spatial.levels d : ℝ) :=
    sub_le_self _ hnonneg
  unfold Parisi.alTiltParam
  exact ⟨div_pos hnum hpos, (div_le_one₀ hpos).mpr hle⟩

end Parisi.AuxLevel.Proofs
