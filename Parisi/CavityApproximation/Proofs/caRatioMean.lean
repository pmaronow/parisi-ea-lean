module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

private lemma caU_eq_exp (h x : ℝ) :
    Parisi.caU h x
      = (Real.exp h * Real.exp (1 * x) + Real.exp (-h) * Real.exp (-1 * x))
          / (Real.exp h + Real.exp (-h)) := by
  have e1 : Real.exp (h + x) = Real.exp h * Real.exp x := Real.exp_add h x
  have e2 : Real.exp (-(h + x)) = Real.exp (-h) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (1 * x) = Real.exp x := by rw [one_mul]
  have e4 : Real.exp (-1 * x) = Real.exp (-x) := by rw [neg_one_mul]
  unfold Parisi.caU
  rw [Real.cosh_eq (h + x), Real.cosh_eq h, e1, e2, e3, e4]
  have hpos : Real.exp h + Real.exp (-h) ≠ 0 := by
    have := Real.exp_pos h
    have := Real.exp_pos (-h)
    positivity
  field_simp

private lemma caExp_pm (n : ℕ) (μ : MeasureTheory.Measure (Parisi.CaVec n)) (v : ℝ)
    (hE : Parisi.caExps μ v) (i : Fin n) :
    (MeasureTheory.Integrable (fun y : Parisi.CaVec n => Real.exp (1 * y i)) μ ∧
      (∫ y, Real.exp (1 * y i) ∂μ) ≤ Real.exp (v / 2)) ∧
    (MeasureTheory.Integrable (fun y : Parisi.CaVec n => Real.exp (-1 * y i)) μ ∧
      (∫ y, Real.exp (-1 * y i) ∂μ) ≤ Real.exp (v / 2)) := by
  unfold Parisi.caExps at hE
  have c1 : (1 : ℝ) ^ 2 * v / 2 = v / 2 := by ring
  have c2 : (-1 : ℝ) ^ 2 * v / 2 = v / 2 := by ring
  obtain ⟨hI1, hL1⟩ := hE i 1
  obtain ⟨hI2, hL2⟩ := hE i (-1)
  rw [c1] at hL1
  rw [c2] at hL2
  exact ⟨⟨hI1, hL1⟩, ⟨hI2, hL2⟩⟩

public theorem caRatioMean : Parisi.caRatioMeanStatement := by
  intro n μ v hE h i
  obtain ⟨⟨hI1, hL1⟩, ⟨hI2, hL2⟩⟩ := caExp_pm n μ v hE i
  have ha : 0 < Real.exp h := Real.exp_pos h
  have hb : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hS : 0 < Real.exp h + Real.exp (-h) := add_pos ha hb
  have hfun : (fun y : Parisi.CaVec n => Parisi.caU h (y i))
      = fun y => (Real.exp h * Real.exp (1 * y i) + Real.exp (-h) * Real.exp (-1 * y i))
          / (Real.exp h + Real.exp (-h)) :=
    funext fun y => caU_eq_exp h (y i)
  have hInt : MeasureTheory.Integrable
      (fun y : Parisi.CaVec n =>
        (Real.exp h * Real.exp (1 * y i) + Real.exp (-h) * Real.exp (-1 * y i))
          / (Real.exp h + Real.exp (-h))) μ :=
    ((hI1.const_mul (Real.exp h)).add (hI2.const_mul (Real.exp (-h)))).div_const _
  rw [hfun]
  refine ⟨hInt, ?_⟩
  rw [MeasureTheory.integral_div, MeasureTheory.integral_add (hI1.const_mul _) (hI2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [div_le_iff₀ hS]
  have m1 : Real.exp h * (∫ y, Real.exp (1 * y i) ∂μ)
      ≤ Real.exp h * Real.exp (v / 2) := mul_le_mul_of_nonneg_left hL1 ha.le
  have m2 : Real.exp (-h) * (∫ y, Real.exp (-1 * y i) ∂μ)
      ≤ Real.exp (-h) * Real.exp (v / 2) := mul_le_mul_of_nonneg_left hL2 hb.le
  have eq : Real.exp (v / 2) * (Real.exp h + Real.exp (-h))
      = Real.exp h * Real.exp (v / 2) + Real.exp (-h) * Real.exp (v / 2) := by ring
  rw [eq]
  linarith

end Parisi.CavityApproximation.Proofs
