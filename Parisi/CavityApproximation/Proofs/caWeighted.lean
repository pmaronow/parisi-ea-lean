module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma caWeighted_mul_le_of_le_div (n K I : ℝ) (hn : 0 < n) (hI : I ≤ K / n) :
    n * I ≤ K := by
  have hn' : n ≠ 0 := hn.ne'
  have h := mul_le_mul_of_nonneg_left hI hn.le
  have e : n * (K / n) = K := by field_simp
  linarith

public theorem caWeighted : Parisi.caWeightedStatement := by
  intro X _ μ f g K n hn hfg hf hg
  dsimp only
  have hI1 : Integrable (fun y => (f y - g y) ^ 2) μ := hfg.1
  have hL1 : ∫ y, (f y - g y) ^ 2 ∂μ ≤ K / n := hfg.2
  have hI2 : Integrable (fun y => ((f y)⁻¹) ^ 2) μ := hf.1
  have hL2 : ∫ y, ((f y)⁻¹) ^ 2 ∂μ ≤ K := hf.2
  have hI3 : Integrable (fun y => ((g y)⁻¹) ^ 2) μ := hg.1
  have hL3 : ∫ y, ((g y)⁻¹) ^ 2 ∂μ ≤ K := hg.2
  have hint : Integrable (fun y => n * (f y - g y) ^ 2) μ := hI1.const_mul n
  have hhalf : Integrable (fun y => (((f y)⁻¹) ^ 2 + ((g y)⁻¹) ^ 2) / 2) μ :=
    (hI2.add hI3).div_const 2
  have e1 : ∫ y, n * (f y - g y) ^ 2 ∂μ = n * ∫ y, (f y - g y) ^ 2 ∂μ :=
    integral_const_mul n (fun y => (f y - g y) ^ 2)
  have e2 : ∫ y, (((f y)⁻¹) ^ 2 + ((g y)⁻¹) ^ 2) / 2 ∂μ
      = ((∫ y, ((f y)⁻¹) ^ 2 ∂μ) + ∫ y, ((g y)⁻¹) ^ 2 ∂μ) / 2 := by
    rw [integral_div, integral_add hI2 hI3]
  have hsum := integral_add hint hhalf
  refine ⟨hint.add hhalf, ?_⟩
  rw [hsum, e1, e2]
  have h1 := caWeighted_mul_le_of_le_div n K _ hn hL1
  linarith

end Parisi.CavityApproximation.Proofs
