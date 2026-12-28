module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private theorem sensField_scale (p : Parisi.Parameters) :
    MeasurePreserving (fun x : ℝ => Real.sqrt p.γ * x)
      (gaussianReal 0 1) (gaussianReal 0 p.γ.toNNReal) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt p.hγ.le, Real.coe_toNNReal _ p.hγ.le]

public theorem SensFieldLaw : Parisi.SensFieldLawStatement := by
  intro p
  exact sensField_scale p

end Parisi.Sensitivity.Proofs
