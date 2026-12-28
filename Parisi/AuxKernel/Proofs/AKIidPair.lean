module
public import Parisi.AuxKernel.Statements.Fields
public import Mathlib.Probability.Independence.InfinitePi

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private lemma gauss_id_integrable :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl

private lemma gauss_sq_integrable :
    Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have h2 := h.integrable_sq
  simpa [sq] using h2

private lemma gauss_sq_integral :
    ∫ x, x * x ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
  simpa [sq] using hv

private lemma gauss_prod_mul_integral :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun x : ℝ => x) (fun y : ℝ => y)
  simp only [integral_id_gaussianReal] at h
  rw [h]
  simp

private lemma gauss_prod_mul_integrable :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  Integrable.mul_prod gauss_id_integrable gauss_id_integrable

private lemma iid_coord_mul {I : Type} [DecidableEq I] (i j : I) :
    Integrable (fun ω : I → ℝ => ω i * ω j) (Measure.infinitePi fun _ : I => gaussianReal 0 1) ∧
      (∫ ω, ω i * ω j ∂(Measure.infinitePi fun _ : I => gaussianReal 0 1)) =
        if i = j then 1 else 0 := by
  set P : Measure (I → ℝ) := Measure.infinitePi fun _ : I => gaussianReal 0 1 with hP
  by_cases hij : i = j
  · subst hij
    have hev : Measurable (fun ω : I → ℝ => ω i) := by fun_prop
    have hg : Measurable (fun x : ℝ => x * x) := by fun_prop
    have hmap : P.map (fun ω : I → ℝ => ω i) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval (fun _ : I => gaussianReal 0 1) i
    constructor
    · have h1 : Integrable (fun x : ℝ => x * x) (P.map (fun ω : I → ℝ => ω i)) := by
        rw [hmap]; exact gauss_sq_integrable
      exact (integrable_map_measure hg.aestronglyMeasurable hev.aemeasurable).1 h1
    · have e : ∫ x, x * x ∂(P.map (fun ω : I → ℝ => ω i)) = ∫ ω, ω i * ω i ∂P :=
        integral_map hev.aemeasurable hg.aestronglyMeasurable
      rw [← e, hmap, gauss_sq_integral]
      simp
  · have hφ : Measurable (fun ω : I → ℝ => (ω i, ω j)) := by fun_prop
    have hg : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
    have hmap : P.map (fun ω : I → ℝ => (ω i, ω j)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      Measure.infinitePi_map_eval_prod hij
    constructor
    · have h1 : Integrable (fun p : ℝ × ℝ => p.1 * p.2)
          (P.map (fun ω : I → ℝ => (ω i, ω j))) := by
        rw [hmap]; exact gauss_prod_mul_integrable
      exact (integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).1 h1
    · have e : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(P.map (fun ω : I → ℝ => (ω i, ω j))) =
          ∫ ω, ω i * ω j ∂P :=
        integral_map hφ.aemeasurable hg.aestronglyMeasurable
      rw [← e, hmap, gauss_prod_mul_integral]
      simp [hij]

public theorem AKIidPair : Parisi.AKIidPairStatement := by
  intro I X _ _ μ f hf i j
  have hfm : Measurable f := hf.measurable
  have hmap : μ.map f = (Parisi.iid I).toMeasure := hf.map_eq
  have hiid : (Parisi.iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 :=
    rfl
  have hg : Measurable (fun ω : I → ℝ => ω i * ω j) := by fun_prop
  obtain ⟨h1, h2⟩ := iid_coord_mul (I := I) i j
  rw [← hiid] at h1 h2
  constructor
  · have h3 : Integrable (fun ω : I → ℝ => ω i * ω j) (μ.map f) := by
      rw [hmap]; exact h1
    exact (integrable_map_measure hg.aestronglyMeasurable hfm.aemeasurable).1 h3
  · have e : ∫ ω, ω i * ω j ∂(μ.map f) = ∫ z, f z i * f z j ∂μ :=
      integral_map hfm.aemeasurable hg.aestronglyMeasurable
    rw [← e, hmap]
    exact h2

end Parisi.AuxKernel.Proofs
