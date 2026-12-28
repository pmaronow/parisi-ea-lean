module
public import Parisi.CavityEvaluation.Statements.Sample

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory

private lemma sum_coord_apply (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, fun ω : Fin n → ℝ => f (ω i)) x = ∑ i, f (x i) :=
  Finset.sum_apply x _ _

private lemma ceAverage_eq_sum_mul (n : ℕ) (f : ℝ → ℝ) :
    Parisi.ceAverage n f = fun x => (∑ i : Fin n, fun ω : Fin n → ℝ => f (ω i)) x * (n : ℝ)⁻¹ := by
  funext x
  unfold Parisi.ceAverage
  rw [sum_coord_apply, div_eq_mul_inv]

private lemma variance_coord_sum (n : ℕ) (ν : Parisi.Law ℝ) (f : ℝ → ℝ) (hf : MemLp f 2 ν.toMeasure) :
    ProbabilityTheory.variance (∑ i : Fin n, fun ω : Fin n → ℝ => f (ω i)) (Parisi.ceProduct n ν)
      = (n : ℝ) * ProbabilityTheory.variance f ν.toMeasure := by
  have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => ν.toMeasure)
    (X := fun _ : Fin n => f) (fun _ => hf)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

public theorem ceVarianceScale : Parisi.ceVarianceScaleStatement := by
  intro n hn ν f hf
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ceAverage_eq_sum_mul, ProbabilityTheory.variance_mul_const, variance_coord_sum n ν f hf]
  field_simp
