module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory

private theorem exp_linear_of_map {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) (s : NNReal) (h : μ.map f = gaussianReal 0 s)
    (t : ℝ) :
    Integrable (fun ω => Real.exp (t * f ω)) μ ∧
      ∫ ω, Real.exp (t * f ω) ∂μ = Real.exp ((s : ℝ) * t ^ 2 / 2) := by
  have hg : Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop
  have hgm : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (μ.map f) :=
    hg.aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (μ.map f) := by
    rw [h]
    exact integrable_exp_mul_gaussianReal t
  refine ⟨(integrable_map_measure hgm hf.aemeasurable).1 hint, ?_⟩
  calc ∫ ω, Real.exp (t * f ω) ∂μ
      = ∫ x, Real.exp (t * x) ∂(μ.map f) := (integral_map hf.aemeasurable hgm).symm
    _ = ∫ x, Real.exp (t * x) ∂(gaussianReal 0 s) := by rw [h]
    _ = mgf id (gaussianReal 0 s) t := rfl
    _ = Real.exp (0 * t + (s : ℝ) * t ^ 2 / 2) :=
        congrFun (mgf_id_gaussianReal (μ := 0) (v := s)) t
    _ = Real.exp ((s : ℝ) * t ^ 2 / 2) := by rw [zero_mul, zero_add]

private theorem measurable_lin {I : Type} [Fintype I] (v : I → ℝ) :
    Measurable (Parisi.Local.lin v) := by
  unfold Parisi.Local.lin
  fun_prop

private theorem sqNorm_nonneg' {I : Type} [Fintype I] (v : I → ℝ) :
    0 ≤ Parisi.Local.sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

public theorem BranchLinearMoment : Parisi.BranchLinearMomentStatement := by
  unfold Parisi.BranchLinearMomentStatement
  intro hG I _ v
  have hmap := (hG.2.2.2.1 I v v).1
  obtain ⟨hint, hval⟩ :=
    exp_linear_of_map ((Parisi.iid I).toMeasure) (Parisi.Local.lin v) (measurable_lin v)
      _ hmap (-4)
  refine ⟨hint, ?_⟩
  rw [hval, Real.coe_toNNReal _ (sqNorm_nonneg' v)]
  congr 1
  ring

end Parisi.Branch.Proofs
