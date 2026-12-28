module
public import Parisi.Guerra.Statements.Coordinates

namespace Parisi.Guerra.Proofs

open MeasureTheory ProbabilityTheory

private theorem scalar_scale (p : Parisi.Parameters) :
    MeasurePreserving (fun x : ℝ => Real.sqrt p.γ * x)
      (gaussianReal 0 1) (gaussianReal 0 p.γ.toNNReal) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt p.hγ.le, Real.coe_toNNReal _ p.hγ.le]

private theorem iid_toMeasure_eq (V : Type) [Fintype V] :
    (Parisi.iid V).toMeasure = Measure.pi fun _ : V => gaussianReal 0 1 := by
  unfold Parisi.iid
  rw [Measure.coe_toProbabilityMeasure, Measure.infinitePi_eq_pi]

public theorem GuerraScaleFields : Parisi.GuerraScaleFieldsStatement := by
  intro p V _
  rw [iid_toMeasure_eq V]
  exact measurePreserving_pi (fun _ : V => gaussianReal 0 1)
    (fun _ : V => gaussianReal 0 p.γ.toNNReal)
    (f := fun _ : V => fun x : ℝ => Real.sqrt p.γ * x)
    (fun _ => scalar_scale p)

end Parisi.Guerra.Proofs
