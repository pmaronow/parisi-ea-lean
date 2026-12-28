module
public import Parisi.CavityEvaluation.Statements.Moments

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma diag_nonneg_of_gram {C : ℝ} {R : Parisi.Overlaps C} (hR : Parisi.Gram R) :
    0 ≤ (R 0 0).val := by
  have h := hR.2 1 (fun _ => 1)
  simpa using h

private lemma diag_le_of_box {C : ℝ} (R : Parisi.Overlaps C) :
    (R 0 0).val ≤ C :=
  (R 0 0).property.2

private lemma block_eq_diagonal (p : Parisi.Parameters) {C : ℝ} (R : Parisi.Overlaps C) :
    Matrix.of (fun i j : Fin 1 => p.t * (R i.val j.val).val) =
      Matrix.diagonal (fun _ : Fin 1 => p.t * (R 0 0).val) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private lemma block_marginal (p : Parisi.Parameters) {C : ℝ} (R : Parisi.Overlaps C)
    (hR : Parisi.Gram R) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (Parisi.Cascade.blockNormal p R 1)
      (gaussianReal 0 (p.t * (R 0 0).val).toNNReal) := by
  have hd : 0 ≤ p.t * (R 0 0).val := mul_nonneg p.ht.le (diag_nonneg_of_gram hR)
  have hpsd : (Matrix.of (fun i j : Fin 1 => p.t * (R i.val j.val).val)).PosSemidef := by
    rw [block_eq_diagonal p R]
    exact Matrix.PosSemidef.diagonal (fun _ => hd)
  have key := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
    (S := Matrix.of (fun i j : Fin 1 => p.t * (R i.val j.val).val)) hpsd (i := (0 : Fin 1))
  simpa [Parisi.Cascade.blockNormal] using key

public theorem ceOneLaw : Parisi.ceOneLawStatement := by
  unfold Parisi.ceOneLawStatement
  intro p C R hR
  have h0 : 0 ≤ (R 0 0).val := diag_nonneg_of_gram hR
  have hd : 0 ≤ p.t * (R 0 0).val := mul_nonneg p.ht.le h0
  have hle : p.t * (R 0 0).val ≤ p.t * C :=
    mul_le_mul_of_nonneg_left (diag_le_of_box R) p.ht.le
  refine ⟨(p.t * (R 0 0).val).toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hd]
    exact hle
  · have hm := block_marginal p R hR
    have hf : Measurable (fun y : EuclideanSpace ℝ (Fin 1) => fun i : Fin 1 => y i) := by
      fun_prop
    unfold Parisi.ceBlock
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) hf]
    exact hm.map_eq

end Parisi.CavityEvaluation.Proofs
