module
public import Parisi.Factor.Statements.Width

namespace Parisi.Factor.Proofs

open MeasureTheory ProbabilityTheory

private theorem faAbsMoment_sq_le {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : Ω → ℝ) (hX : MemLp X 2 P.toMeasure) :
    (∫ x, |X x| ∂P.toMeasure) ^ 2 ≤ ∫ x, X x ^ 2 ∂P.toMeasure := by
  have hY : MemLp (fun x => |X x|) 2 P.toMeasure := by
    simpa [Real.norm_eq_abs] using hX.norm
  have hv : 0 ≤ (∫ x, |X x| ^ 2 ∂P.toMeasure) - (∫ x, |X x| ∂P.toMeasure) ^ 2 := by
    have h := variance_nonneg (fun x => |X x|) P.toMeasure
    rw [variance_eq_sub hY] at h
    exact h
  have hsq : (∫ x, |X x| ^ 2 ∂P.toMeasure) = ∫ x, X x ^ 2 ∂P.toMeasure := by
    simp only [sq_abs]
  linarith

public theorem faAbsMoment : Parisi.faAbsMomentStatement := by
  intro Ω _ P X hX
  have hXi : Integrable X P.toMeasure := hX.integrable (by norm_num)
  refine ⟨hXi.abs, ?_⟩
  exact Real.le_sqrt_of_sq_le (faAbsMoment_sq_le P X hX)

end Parisi.Factor.Proofs
