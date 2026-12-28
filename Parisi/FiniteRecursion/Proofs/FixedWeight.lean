module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade Parisi.FiniteRecursion

private lemma measurable_child_coord {r : ℕ} (i : Fin r) :
    Measurable (fun w : Marks r ℝ × Branches r => w.1 i (child w.2 i)) := by
  refine measurable_from_prod_countable_left (fun y => ?_)
  show Measurable fun x : Marks r ℝ => x i (child y i)
  exact (measurable_pi_apply (child y i)).comp (measurable_pi_apply i)

private lemma measurable_linear_pathMarks {r : ℕ} (d : Fin r → ℝ) :
    Measurable (fun w : Marks r ℝ × Branches r => linear d (pathMarks w.2 w.1)) := by
  unfold linear
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  exact measurable_const.mul (measurable_child_coord i)

private lemma measurable_exp_tilt_pathMarks {r : ℕ} (d : Fin r → ℝ) (c : ℝ) :
    Measurable (fun w : Marks r ℝ × Branches r => Real.exp (tilt d c (pathMarks w.2 w.1))) := by
  have h : Measurable (fun w : Marks r ℝ × Branches r => c * linear d (pathMarks w.2 w.1)) :=
    measurable_const.mul (measurable_linear_pathMarks d)
  exact Real.continuous_exp.measurable.comp h

private lemma measurable_exp_tilt_branch_first {r : ℕ} (d : Fin r → ℝ) (c : ℝ) :
    Measurable (fun p : Branches r × Marks r ℝ => Real.exp (tilt d c (pathMarks p.1 p.2))) :=
  (measurable_exp_tilt_pathMarks d c).comp measurable_swap

public theorem FixedWeight : Parisi.FiniteRecursion.FixedWeightStatement := by
  unfold Parisi.FiniteRecursion.FixedWeightStatement
  intro hG hLaw hMom r d hd w

  have hM : ∀ α : Branches r,
      Integrable (fun z => Real.exp (tilt d (-2) (pathMarks α z)))
        (markLaw (normals r)).toMeasure ∧
      (∫ z, Real.exp (tilt d (-2) (pathMarks α z)) ∂(markLaw (normals r)).toMeasure) =
        Real.exp (2 * ∑ i, d i) :=
    fun α => hMom hG hLaw r d hd α

  have hnorm : ∀ α : Branches r,
      (∫ z, ‖Real.exp (tilt d (-2) (pathMarks α z))‖ ∂(markLaw (normals r)).toMeasure) =
        Real.exp (2 * ∑ i, d i) := by
    intro α
    rw [← (hM α).2]
    exact integral_congr_ae
      (ae_of_all _ fun z => Real.norm_of_nonneg (Real.exp_pos _).le)

  have hint : Integrable (fun p : Branches r × Marks r ℝ => Real.exp (tilt d (-2) (pathMarks p.1 p.2)))
      (w.toMeasure.prod (markLaw (normals r)).toMeasure) := by
    refine (integrable_prod_iff (measurable_exp_tilt_branch_first d (-2)).aestronglyMeasurable).2
      ⟨ae_of_all _ fun α => (hM α).1, ?_⟩
    refine (integrable_const (Real.exp (2 * ∑ i, d i))).congr (ae_of_all _ fun α => ?_)
    exact (hnorm α).symm

  have hswap :
      (∫ α, ∫ z, Real.exp (tilt d (-2) (pathMarks α z)) ∂(markLaw (normals r)).toMeasure
        ∂w.toMeasure) =
      ∫ z, ∫ α, Real.exp (tilt d (-2) (pathMarks α z)) ∂w.toMeasure
        ∂(markLaw (normals r)).toMeasure :=
    integral_integral_swap hint
  calc ∫ z, mass d (-2) (w, z) ∂(markLaw (normals r)).toMeasure
      = ∫ z, ∫ α, Real.exp (tilt d (-2) (pathMarks α z)) ∂w.toMeasure
          ∂(markLaw (normals r)).toMeasure := rfl
    _ = ∫ α, ∫ z, Real.exp (tilt d (-2) (pathMarks α z)) ∂(markLaw (normals r)).toMeasure
          ∂w.toMeasure := hswap.symm
    _ = ∫ _α, Real.exp (2 * ∑ i, d i) ∂w.toMeasure :=
          integral_congr_ae (ae_of_all _ fun α => (hM α).2)
    _ = Real.exp (2 * ∑ i, d i) := by
          rw [integral_const, probReal_univ, one_smul]

end Parisi.FiniteRecursion.Proofs
