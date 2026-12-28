module
public import Parisi.CorrelationAlgebra.Statements.Bounds
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Linarith

namespace Parisi.CorrelationAlgebra.Proofs

open MeasureTheory

private lemma quad_nonneg_of_variance (Ω : Type) [MeasurableSpace Ω] (μ : Parisi.Law Ω)
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure) (r : ℝ) :
    0 ≤ ProbabilityTheory.variance X μ.toMeasure * (r * r) +
      (2 * ProbabilityTheory.covariance X Y μ.toMeasure) * r +
      ProbabilityTheory.variance Y μ.toMeasure := by
  have hrX : MemLp (fun ω => r * X ω) 2 μ.toMeasure := hX.const_mul r
  have hsum := ProbabilityTheory.variance_add hrX hY
  rw [ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.covariance_const_mul_left] at hsum
  have hnn := ProbabilityTheory.variance_nonneg ((fun ω => r * X ω) + Y) μ.toMeasure
  have hexp : ProbabilityTheory.variance X μ.toMeasure * (r * r) +
      (2 * ProbabilityTheory.covariance X Y μ.toMeasure) * r +
      ProbabilityTheory.variance Y μ.toMeasure =
      r ^ 2 * ProbabilityTheory.variance X μ.toMeasure +
      2 * (r * ProbabilityTheory.covariance X Y μ.toMeasure) +
      ProbabilityTheory.variance Y μ.toMeasure := by
    ring
  rw [hexp]
  have hnn' : 0 ≤ ProbabilityTheory.variance ((fun ω => r * X ω) + Y) μ.toMeasure := hnn
  linarith only [hnn', hsum]

private lemma discrim_nonpos_of_variance (Ω : Type) [MeasurableSpace Ω] (μ : Parisi.Law Ω)
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure) :
    discrim (ProbabilityTheory.variance X μ.toMeasure)
      (2 * ProbabilityTheory.covariance X Y μ.toMeasure)
      (ProbabilityTheory.variance Y μ.toMeasure) ≤ 0 :=
  discrim_le_zero (fun r => quad_nonneg_of_variance Ω μ X Y hX hY r)

public theorem corrAlgCovariance : Parisi.corrAlgCovarianceStatement := by
  unfold Parisi.corrAlgCovarianceStatement
  intro Ω _ μ X Y hX hY
  have hd := discrim_nonpos_of_variance Ω μ X Y hX hY
  unfold discrim at hd
  linarith only [hd]

end Parisi.CorrelationAlgebra.Proofs
