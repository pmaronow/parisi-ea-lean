module
public import Parisi.AuxKernel.Statements.Fields

open MeasureTheory ProbabilityTheory

namespace Parisi.AuxKernel.Proofs

private lemma norm_exp_eq (t : ℝ) : ‖Real.exp t‖ = Real.exp t :=
  Real.norm_of_nonneg (Real.exp_pos t).le

private lemma gauss_exp_integral (v : ℝ) (hv : 0 ≤ v) :
    ∫ w, Real.exp (1 * w) ∂(gaussianReal 0 v.toNNReal) = Real.exp (v / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) 1
  simp only [mgf, id] at h
  rw [h, Real.coe_toNNReal v hv]
  congr 1
  ring

private lemma fiber_integral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hg : MeasurePreserving g μ (gaussianReal 0 v.toNNReal)) :
    Integrable (fun x => Real.exp (g x)) μ ∧
      ∫ x, Real.exp (g x) ∂μ = Real.exp (v / 2) := by
  have hA : AEMeasurable g μ := hg.measurable.aemeasurable
  have hexp : Integrable (fun w : ℝ => Real.exp (1 * w)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal 1
  constructor
  · have h1 : Integrable (fun w : ℝ => Real.exp (1 * w)) (Measure.map g μ) := by
      rw [hg.map_eq]
      exact hexp
    have h2 := (integrable_map_measure h1.aestronglyMeasurable hA).mp h1
    simpa only [Function.comp_def, one_mul] using h2
  · have hfm : AEStronglyMeasurable (fun w : ℝ => Real.exp (1 * w)) (Measure.map g μ) := by
      rw [hg.map_eq]
      exact hexp.aestronglyMeasurable
    have h3 := integral_map hA hfm
    rw [hg.map_eq, gauss_exp_integral v hv] at h3
    simp only [one_mul] at h3
    exact h3.symm

public theorem AKExpMean : Parisi.AKExpMeanStatement := by
  intro X Y _ _ _ _ μ ν v hv f hf
  have hmeas : Measurable (fun p : X × Y => Real.exp (f p.1 p.2)) :=
    measurable_from_prod_countable_left (fun y => ((hf y).measurable).exp)
  have hfib : ∀ y, Integrable (fun x => Real.exp (f x y)) μ.toMeasure ∧
      ∫ x, Real.exp (f x y) ∂μ.toMeasure = Real.exp (v / 2) :=
    fun y => fiber_integral μ.toMeasure (fun x => f x y) v hv (hf y)
  have hprod : Integrable (fun p : X × Y => Real.exp (f p.1 p.2))
      (μ.toMeasure.prod ν.toMeasure) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (hfib y).1, ?_⟩
    refine (integrable_const (Real.exp (v / 2))).congr (ae_of_all _ fun y => ?_)
    simp only [norm_exp_eq]
    exact (hfib y).2.symm
  refine ⟨hprod.prod_right_ae, hprod.integral_prod_left, ?_⟩
  have hu : Integrable (Function.uncurry fun x y => Real.exp (f x y))
      (μ.toMeasure.prod ν.toMeasure) := hprod
  have hinner : ∀ y, ∫ x, Real.exp (f x y) ∂μ.toMeasure = Real.exp (v / 2) :=
    fun y => (hfib y).2
  rw [integral_integral_swap hu]
  simp only [hinner, integral_const, probReal_univ, one_smul]

end Parisi.AuxKernel.Proofs
