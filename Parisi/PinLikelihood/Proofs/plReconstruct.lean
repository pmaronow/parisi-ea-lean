module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open Parisi

private theorem plReconstruct_slope_ne (g v : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    plSlope g v ≠ 0 := by
  have hgv : 0 < g + v := by linarith
  unfold plSlope
  exact (div_pos (Real.sqrt_pos.mpr hg) (Real.sqrt_pos.mpr hgv)).ne'

private theorem plReconstruct_key (g v b : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    (plSlope g v)⁻¹ * (b / Real.sqrt (g + v)) = (Real.sqrt g)⁻¹ * b := by
  have hgv : 0 < g + v := by linarith
  have h1 : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have h2 : Real.sqrt (g + v) ≠ 0 := (Real.sqrt_pos.mpr hgv).ne'
  unfold plSlope
  rw [inv_div]
  field_simp

private theorem plReconstruct_site (g v a b : ℝ) (hg : 0 < g) (hv : 0 ≤ v) :
    (plSlope g v)⁻¹ * (plSlope g v * a + b / Real.sqrt (g + v)) =
      a + (Real.sqrt g)⁻¹ * b := by
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (plReconstruct_slope_ne g v hg hv), one_mul,
    plReconstruct_key g v b hg hv]

public theorem plReconstruct : Parisi.plReconstructStatement := by
  intro hnn _hsc p d L B z
  constructor
  · funext c
    rcases c with y | e
    · simp only [plR, plT, plA, Sum.elim_inl]
      exact plReconstruct_site _ _ _ _ p.hγ (hnn p d L B y)
    · simp only [plR, plT, plA, plClean, Sum.elim_inr]
  · intro c hc
    rcases c with y | e
    · simp [Parisi.Spatial.incident] at hc
    · simp [plA]

end Parisi.PinLikelihood.Proofs
