module
public import Parisi.FiniteRecursion.Statements.Mark

namespace Parisi.FiniteRecursion.Proofs

private theorem std_integrable_exp (c : ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => Real.exp (c * z))
      (ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.integrable_exp_mul_gaussianReal c

private theorem std_integral_exp (c : ℝ) :
    (∫ z, Real.exp (c * z) ∂(ProbabilityTheory.gaussianReal 0 1)) = Real.exp (c ^ 2 / 2) := by
  have h : ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) c
      = Real.exp (c ^ 2 / 2) := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  exact h

private theorem std_integrable_exp_abs (c : ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => Real.exp (|c * z|))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hsum : MeasureTheory.Integrable (fun z : ℝ => Real.exp (c * z) + Real.exp ((-c) * z))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (std_integrable_exp c).add (std_integrable_exp (-c))
  refine hsum.mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (continuous_abs.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ (fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos (|c * z|)).le]
    have hpos1 : 0 < Real.exp (c * z) := Real.exp_pos _
    have hpos2 : 0 < Real.exp ((-c) * z) := Real.exp_pos _
    rcases le_total 0 (c * z) with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      have he : -(c * z) = (-c) * z := by ring
      rw [he]
      linarith

public theorem NormalMoment : Parisi.FiniteRecursion.NormalMomentStatement := by
  unfold Parisi.FiniteRecursion.NormalMomentStatement
  intro c
  have hn : Parisi.FiniteRecursion.normal.toMeasure = ProbabilityTheory.gaussianReal 0 1 := rfl
  rw [hn]
  exact ⟨std_integrable_exp c, std_integral_exp c, std_integrable_exp_abs c⟩

end Parisi.FiniteRecursion.Proofs
