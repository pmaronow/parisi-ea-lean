module
public import Parisi.AuxPath.Statements.Smooth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Add

namespace Parisi.AuxPath.Proofs

open MeasureTheory Metric Filter Topology
open scoped ContDiff

private theorem auxSm_iter_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : ContDiff ℝ ∞ W) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n W) :=
  hW.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)

private theorem auxSm_pseudoMetrizable_clm (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M] :
    TopologicalSpace.PseudoMetrizableSpace (E →L[ℝ] M) := by
  have : PseudoMetricSpace (E →L[ℝ] M) := inferInstance
  infer_instance

private theorem auxSm_iter_fderiv_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : ContDiff ℝ ∞ W) (n : ℕ) :
    Continuous (fderiv ℝ (iteratedFDeriv ℝ n W)) := by
  have h : ContDiff ℝ 1 (iteratedFDeriv ℝ n W) :=
    hW.iteratedFDeriv_right (m := 1) (i := n) (by simp)
  exact h.continuous_fderiv one_ne_zero

private theorem auxSm_cont_translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} (T : (I → ℝ) →L[ℝ] E) (u : E) :
    Continuous fun y : I → ℝ => u + T y :=
  continuous_const.add T.continuous

private theorem auxSm_translate_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {W : E → ℝ} (hW : ContDiff ℝ ∞ W) (n : ℕ) (T : (I → ℝ) →L[ℝ] E)
    (y : I → ℝ) (u : E) :
    HasFDerivAt (fun v : E => iteratedFDeriv ℝ n W (v + T y))
      (fderiv ℝ (iteratedFDeriv ℝ n W) (u + T y)) u :=
  (hasFDerivAt_comp_add_right (T y)).2
    (auxSm_iter_differentiable hW n (u + T y)).hasFDerivAt

public theorem auxPathSmUnder : Parisi.auxPathSmUnderStatement := by
  intro E _ _ _ I _ T W hrel hloc hint
  obtain ⟨hW, -, hCn⟩ := hrel
  obtain ⟨-, hint2⟩ := hint
  unfold auxPathSmDifferentiate
  intro n x0
  obtain ⟨B, hB, hBle⟩ := hloc x0
  obtain ⟨C, hC0, hCle⟩ := hCn (n + 1)
  have hPM := auxSm_pseudoMetrizable_clm E (E [×n]→L[ℝ] ℝ)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u y => iteratedFDeriv ℝ n W (u + T y))
    (F' := fun u y => fderiv ℝ (iteratedFDeriv ℝ n W) (u + T y))
    (bound := fun y => C * B y) (ball_mem_nhds x0 one_pos)
    (Filter.Eventually.of_forall fun u =>
      ((auxSm_iter_differentiable hW n).continuous.comp
        (auxSm_cont_translate T u)).aestronglyMeasurable)
    (hint2 n x0)
    (((auxSm_iter_fderiv_continuous hW n).comp
      (auxSm_cont_translate T x0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y u hu => by
      show ‖fderiv ℝ (iteratedFDeriv ℝ n W) (u + T y)‖ ≤ C * B y
      rw [norm_fderiv_iteratedFDeriv]
      exact (hCle (u + T y)).trans (mul_le_mul_of_nonneg_left (hBle u hu y) hC0))
    (hB.const_mul C)
    (Filter.Eventually.of_forall fun y u _ => auxSm_translate_hasFDerivAt hW n T y u)

end Parisi.AuxPath.Proofs
