module
public import Parisi.CavityApproximation.Statements.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory ProbabilityTheory

private lemma caMGF_integrable {n : ℕ} (μ : Measure (Parisi.CaVec n)) (i : Fin n) (a : ℝ)
    (s : ℝ) (h : μ.map (fun y => y i) = gaussianReal 0 a.toNNReal) :
    Integrable (fun y => Real.exp (s * y i)) μ := by
  have hf : AEMeasurable (fun y : Parisi.CaVec n => y i) μ :=
    (measurable_pi_apply i).aemeasurable
  have hgm : Measurable (fun x : ℝ => Real.exp (s * x)) := by fun_prop
  have hg : AEStronglyMeasurable (fun x : ℝ => Real.exp (s * x)) (μ.map (fun y => y i)) :=
    hgm.aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => Real.exp (s * x)) (μ.map (fun y => y i)) := by
    rw [h]
    exact integrable_exp_mul_gaussianReal s
  exact (integrable_map_measure hg hf).mp hint

private lemma caMGF_value {n : ℕ} (μ : Measure (Parisi.CaVec n)) (i : Fin n) (a : ℝ)
    (ha : 0 ≤ a) (s : ℝ) (h : μ.map (fun y => y i) = gaussianReal 0 a.toNNReal) :
    ∫ y, Real.exp (s * y i) ∂μ = Real.exp (a * s ^ 2 / 2) := by
  have hf : AEMeasurable (fun y : Parisi.CaVec n => y i) μ :=
    (measurable_pi_apply i).aemeasurable
  have hgm : Measurable (fun x : ℝ => Real.exp (s * x)) := by fun_prop
  have hg : AEStronglyMeasurable (fun x : ℝ => Real.exp (s * x)) (μ.map (fun y => y i)) :=
    hgm.aestronglyMeasurable
  have key : ∫ y, Real.exp (s * y i) ∂μ
      = ∫ x, Real.exp (s * x) ∂(μ.map (fun y => y i)) :=
    (integral_map hf hg).symm
  have hm : mgf id (gaussianReal 0 a.toNNReal) s
      = Real.exp (0 * s + ((a.toNNReal : NNReal) : ℝ) * s ^ 2 / 2) :=
    congrFun mgf_id_gaussianReal s
  have hm' : ∫ x, Real.exp (s * x) ∂(gaussianReal 0 a.toNNReal)
      = Real.exp (0 * s + ((a.toNNReal : NNReal) : ℝ) * s ^ 2 / 2) := hm
  rw [key, h, hm', Real.coe_toNNReal a ha]
  congr 1
  ring

private lemma caMGF_bound (a v s : ℝ) (hav : a ≤ v) :
    Real.exp (a * s ^ 2 / 2) ≤ Real.exp (s ^ 2 * v / 2) := by
  apply Real.exp_le_exp.mpr
  have h1 : s ^ 2 * a ≤ s ^ 2 * v := mul_le_mul_of_nonneg_left hav (sq_nonneg s)
  nlinarith [h1]

public theorem caMGF : Parisi.caMGFStatement := by
  intro n μ i a v ha hav h s
  refine ⟨caMGF_integrable μ i a s h, ?_⟩
  rw [caMGF_value μ i a ha s h]
  exact caMGF_bound a v s hav

end Parisi.CavityApproximation.Proofs
