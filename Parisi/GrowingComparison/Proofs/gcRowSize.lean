module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial

private lemma rho_nonneg_gcRowSize (d : Dim) (L : Side) : 0 ≤ rho d L := by
  unfold rho
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma two_sqrt_sq_gcRowSize (d : Dim) (L : Side) :
    (2 * Real.sqrt (rho d L)) ^ 2 = 4 * rho d L := by
  rw [mul_pow, Real.sq_sqrt (rho_nonneg_gcRowSize d L)]
  norm_num

public theorem gcRowSize : Parisi.gcRowSizeStatement := by
  intro p d L hF
  obtain ⟨_, _, hRowAll⟩ := hF
  obtain ⟨_, hb⟩ := hRowAll (unit d L)
  calc sizeSq (gcRow d L)
      ≤ (2 * Real.sqrt (rho d L)) ^ 2 := hb 0
    _ = 4 * rho d L := two_sqrt_sq_gcRowSize d L

end Parisi.GrowingComparison.Proofs
