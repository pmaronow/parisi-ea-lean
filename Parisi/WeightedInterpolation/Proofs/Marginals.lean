module
public import Parisi.WeightedInterpolation.Statements.Endpoints

namespace Parisi.WeightedInterpolation.Proofs

open MeasureTheory

variable {S : Type} [Fintype S] {n : ℕ}

private lemma path_one_eq (w : S → ℝ) (U V : Factor S n) :
    path w U V 1 = fun z => logZ w (field U z.1) := by
  funext z
  unfold path sample
  congr 1
  funext i
  simp [mix]

private lemma path_zero_eq (w : S → ℝ) (U V : Factor S n) :
    path w U V 0 = fun z => logZ w (field V z.2) := by
  funext z
  unfold path sample
  congr 1
  funext i
  simp [mix]

private lemma integrable_first (w : S → ℝ) (U V : Factor S n)
    (h : Integrable (path w U V 1) (joint n)) :
    Integrable (fun g => logZ w (field U g)) (normal n) := by
  have h' : Integrable (fun z : Inputs n => logZ w (field U z.1)) (joint n) := by
    have := h
    rw [path_one_eq] at this
    exact this
  exact h'.of_comp_fst (IsProbabilityMeasure.ne_zero _)

private lemma integrable_second (w : S → ℝ) (U V : Factor S n)
    (h : Integrable (path w U V 0) (joint n)) :
    Integrable (fun g => logZ w (field V g)) (normal n) := by
  have h' : Integrable (fun z : Inputs n => logZ w (field V z.2)) (joint n) := by
    have := h
    rw [path_zero_eq] at this
    exact this
  exact h'.of_comp_snd (IsProbabilityMeasure.ne_zero _)

private lemma expectation_first (w : S → ℝ) (U V : Factor S n) :
    expectation w U V 1 = ∫ g, logZ w (field U g) ∂normal n := by
  have e : expectation w U V 1 = ∫ z : Inputs n, logZ w (field U z.1) ∂joint n := by
    unfold expectation
    rw [path_one_eq]
  have key := integral_fun_fst (μ := normal n) (ν := normal n)
    (fun g => logZ w (field U g))
  rw [probReal_univ, one_smul] at key
  rw [e]
  exact key

private lemma expectation_second (w : S → ℝ) (U V : Factor S n) :
    expectation w U V 0 = ∫ g, logZ w (field V g) ∂normal n := by
  have e : expectation w U V 0 = ∫ z : Inputs n, logZ w (field V z.2) ∂joint n := by
    unfold expectation
    rw [path_zero_eq]
  have key := integral_fun_snd (μ := normal n) (ν := normal n)
    (fun g => logZ w (field V g))
  rw [probReal_univ, one_smul] at key
  rw [e]
  exact key

public theorem Marginals : Parisi.WeightedInterpolation.MarginalsStatement := by
  intro S _ w n U V h1 h0
  exact ⟨integrable_first w U V h1, integrable_second w U V h0,
    expectation_first w U V, expectation_second w U V⟩

end Parisi.WeightedInterpolation.Proofs
