module
public import Parisi.Concentration.Statements.Tails

namespace Parisi.Concentration.Proofs

open MeasureTheory ProbabilityTheory

private lemma chernoff_exponent (t L : ℝ) (hL : L ≠ 0) :
    -(t / L ^ 2) * t + (t / L ^ 2) ^ 2 * L ^ 2 / 2 = -(t ^ 2) / (2 * L ^ 2) := by
  field_simp
  ring

public theorem ConcChernoff : Parisi.ConcChernoffStatement := by
  unfold Parisi.ConcChernoffStatement Parisi.concUpper
  intro n Q f L hL _hf hmgf t ht
  have hL2 : (0 : ℝ) < L ^ 2 := pow_pos hL 2
  have ha : 0 < t / L ^ 2 := div_pos ht hL2
  obtain ⟨hint, hbound⟩ := hmgf (t / L ^ 2) ha
  have hint' : Integrable (fun x => Real.exp (t / L ^ 2 * Parisi.concCenter Q f x))
      Q.toMeasure := hint
  have hmgf_le : mgf (Parisi.concCenter Q f) Q.toMeasure (t / L ^ 2)
      ≤ Real.exp ((t / L ^ 2) ^ 2 * L ^ 2 / 2) := hbound
  have key := measure_ge_le_exp_mul_mgf (X := Parisi.concCenter Q f) (μ := Q.toMeasure)
    t ha.le hint'
  have h1 := mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos (-(t / L ^ 2) * t)).le
  have h2 : Real.exp (-(t / L ^ 2) * t) * Real.exp ((t / L ^ 2) ^ 2 * L ^ 2 / 2)
      = Real.exp (-(t ^ 2) / (2 * L ^ 2)) := by
    rw [← Real.exp_add, chernoff_exponent t L hL.ne']
  exact key.trans (h1.trans h2.le)

end Parisi.Concentration.Proofs
