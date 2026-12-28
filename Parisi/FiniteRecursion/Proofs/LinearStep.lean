module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

private theorem standard_eq_normal :
    Parisi.standard = Parisi.FiniteRecursion.normal.toMeasure := rfl

private theorem sq_half_eq (m v : ℝ) (hv : 0 ≤ v) :
    (m * Real.sqrt v) ^ 2 / 2 = m * m * v / 2 := by
  rw [mul_pow, Real.sq_sqrt hv]
  ring

private theorem integral_exp_affine (m v x : ℝ) (hv : 0 ≤ v)
    (hN : Parisi.FiniteRecursion.NormalMomentStatement) :
    ∫ z, Real.exp (m * id (x + Real.sqrt v * z)) ∂Parisi.standard =
      Real.exp (m * x) * Real.exp (m * m * v / 2) := by
  rw [standard_eq_normal]
  have hfun : (fun z : ℝ => Real.exp (m * id (x + Real.sqrt v * z))) =
      fun z : ℝ => Real.exp (m * x) * Real.exp (m * Real.sqrt v * z) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    simp only [id_eq]
    ring
  have hmom : ∫ z, Real.exp (m * Real.sqrt v * z)
      ∂Parisi.FiniteRecursion.normal.toMeasure =
      Real.exp ((m * Real.sqrt v) ^ 2 / 2) :=
    (hN (m * Real.sqrt v)).2.1
  rw [hfun, MeasureTheory.integral_const_mul, hmom, sq_half_eq m v hv]

private theorem smooth_id_eq (m v x : ℝ) (hm : 0 < m) (hv : 0 ≤ v)
    (hN : Parisi.FiniteRecursion.NormalMomentStatement) :
    Parisi.smooth m v id x = x + m * v / 2 := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  unfold Parisi.smooth
  simp only [hm0, ↓reduceIte]
  rw [integral_exp_affine m v x hv hN,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    div_eq_iff hm0]
  ring

public theorem LinearStep : Parisi.FiniteRecursion.LinearStepStatement := by
  unfold Parisi.FiniteRecursion.LinearStepStatement
  intro hN m v x hm hv
  exact smooth_id_eq m v x hm hv hN

end Parisi.FiniteRecursion.Proofs
