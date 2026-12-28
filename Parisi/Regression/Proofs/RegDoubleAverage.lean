module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

open MeasureTheory

private lemma regDA_weight_sum {I : Type} [Fintype I] (w : I → ℝ) (hsum : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j = 1 := by
  calc ∑ i, ∑ j, w i * w j = ∑ i, w i * ∑ j, w j := by simp_rw [Finset.mul_sum]
    _ = (∑ i, w i) * ∑ j, w j := by rw [Finset.sum_mul]
    _ = 1 := by rw [hsum, one_mul]

private lemma regDA_integrable {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)
    (w : I → ℝ) (f : I → I → X → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun x => ∑ i, ∑ j, w i * w j * f i j x) μ := by
  refine integrable_finsetSum Finset.univ (fun i _ => ?_)
  exact integrable_finsetSum Finset.univ (fun j _ => (hf i j).const_mul (w i * w j))

private lemma regDA_integral_eq {I X : Type} [Fintype I] [MeasurableSpace X] (μ : Measure X)
    (w : I → ℝ) (f : I → I → X → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, (∑ i, ∑ j, w i * w j * f i j x) ∂μ) =
      ∑ i, ∑ j, w i * w j * ∫ x, f i j x ∂μ := by
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hf i j).const_mul (w i * w j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum Finset.univ (fun j _ => (hf i j).const_mul (w i * w j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul]

public theorem RegDoubleAverage : Parisi.RegDoubleAverageStatement := by
  intro I X _ _ μ w f B hw hsum hf
  have hI : ∀ i j, Integrable (f i j) μ := fun i j => (hf i j).1
  show Integrable (fun x => ∑ i, ∑ j, w i * w j * f i j x) μ ∧
    (∫ x, (∑ i, ∑ j, w i * w j * f i j x) ∂μ) ≤ B
  refine ⟨regDA_integrable μ w f hI, ?_⟩
  rw [regDA_integral_eq μ w f hI]
  have hle : ∑ i, ∑ j, w i * w j * ∫ x, f i j x ∂μ ≤ ∑ i, ∑ j, w i * w j * B :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hf i j).2 (mul_nonneg (hw i) (hw j))))
  calc ∑ i, ∑ j, w i * w j * ∫ x, f i j x ∂μ ≤ ∑ i, ∑ j, w i * w j * B := hle
    _ = (∑ i, ∑ j, w i * w j) * B := by simp only [Finset.sum_mul]
    _ = B := by rw [regDA_weight_sum w hsum, one_mul]

end Parisi.Regression.Proofs
