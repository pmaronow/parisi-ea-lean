module
public import Parisi.AuxLevel.Statements.Bounds

namespace Parisi.AuxLevel.Proofs

private lemma rho_nonneg' (d : Parisi.Dim) (L : Parisi.Side) :
    0 ≤ Parisi.Spatial.rho d L := by
  unfold Parisi.Spatial.rho
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma alN_nonneg' (d : Parisi.Dim) (L : Parisi.Side) :
    0 ≤ Parisi.alN d L := by
  unfold Parisi.alN
  exact Nat.cast_nonneg _

private lemma levels_nonneg' (d : Parisi.Dim) :
    (0 : ℝ) ≤ (Parisi.Spatial.levels d : ℝ) :=
  Nat.cast_nonneg _

private lemma sq_scaled_le (N ρ δ E : ℝ) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hE : E ^ 2 ≤ 2 * N ^ 2 * ρ) :
    (E / Real.sqrt δ) ^ 2 ≤ (N * Real.sqrt (2 * ρ / δ)) ^ 2 := by
  have hq : 0 ≤ 2 * ρ / δ := div_nonneg (by linarith) hδ.le
  rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hq]
  have key : N ^ 2 * (2 * ρ / δ) = (2 * N ^ 2 * ρ) / δ := by ring
  rw [key]
  exact div_le_div_of_nonneg_right hE hδ.le

private lemma abs_le_of_sq_le_sq_nonneg (x y : ℝ) (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) :
    |x| ≤ y :=
  abs_le_of_sq_le_sq h hy

public theorem ALScaleError : Parisi.ALScaleErrorStatement := by
  intro d L E hδ hE
  have hN : 0 ≤ Parisi.alN d L := alN_nonneg' d L
  have hlev : (0 : ℝ) ≤ (Parisi.Spatial.levels d : ℝ) := levels_nonneg' d
  have hsq := sq_scaled_le (Parisi.alN d L) (Parisi.Spatial.rho d L)
    (Parisi.Spatial.delta d) E (rho_nonneg' d L) hδ hE
  have hy : 0 ≤ Parisi.alN d L * Real.sqrt (2 * Parisi.Spatial.rho d L / Parisi.Spatial.delta d) :=
    mul_nonneg hN (Real.sqrt_nonneg _)
  have habs := abs_le_of_sq_le_sq_nonneg _ _ hsq hy
  unfold Parisi.alErr
  calc |(Parisi.Spatial.levels d : ℝ) * (E / Real.sqrt (Parisi.Spatial.delta d))|
      = (Parisi.Spatial.levels d : ℝ) * |E / Real.sqrt (Parisi.Spatial.delta d)| := by
        rw [abs_mul, abs_of_nonneg hlev]
    _ ≤ (Parisi.Spatial.levels d : ℝ) *
          (Parisi.alN d L * Real.sqrt (2 * Parisi.Spatial.rho d L / Parisi.Spatial.delta d)) :=
        mul_le_mul_of_nonneg_left habs hlev
    _ = Parisi.alN d L * ((Parisi.Spatial.levels d : ℝ) *
          Real.sqrt (2 * Parisi.Spatial.rho d L / Parisi.Spatial.delta d)) := by ring

end Parisi.AuxLevel.Proofs
