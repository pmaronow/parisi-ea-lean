module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory
open scoped ENNReal

private noncomputable def empMeasure (n : ℕ) (x : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

private lemma natCast_ne_zero_enn {n : ℕ} (hn : 0 < n) : (n : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast hn.ne'

private lemma dirac_integrable_real (f : ℝ → ℝ) (a : ℝ) :
    Integrable f (Measure.dirac a) :=
  integrable_dirac (by simp)

private lemma sum_dirac_integrable (n : ℕ) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ i, Measure.dirac (x i)) :=
  integrable_finsetSum_measure.2 (fun i _ => dirac_integrable_real f (x i))

private lemma empMeasure_integrable {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (empMeasure n x) :=
  (sum_dirac_integrable n x f).smul_measure (ENNReal.inv_ne_top.mpr (natCast_ne_zero_enn hn))

private lemma empMeasure_univ {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    empMeasure n x Set.univ = 1 := by
  unfold empMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (natCast_ne_zero_enn hn) (ENNReal.natCast_ne_top n)

private lemma empMeasure_isProb {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    IsProbabilityMeasure (empMeasure n x) :=
  ⟨empMeasure_univ hn x⟩

private lemma empMeasure_integral {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(empMeasure n x) = Parisi.ceAverage n f x := by
  unfold empMeasure Parisi.ceAverage
  rw [integral_smul_measure,
    integral_finsetSum_measure (μ := fun i => Measure.dirac (x i))
      (fun i _ => dirac_integrable_real f (x i))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_inv_mul]

public theorem ceEmpirical : Parisi.ceEmpiricalStatement := by
  intro n hn x
  refine ⟨⟨empMeasure n x, empMeasure_isProb hn x⟩, fun f => ⟨?_, ?_⟩⟩
  · exact empMeasure_integrable hn x f
  · exact empMeasure_integral x f

end Parisi.CavityEvaluation.Proofs
