module
public import Parisi.TorusProfile.Statements.Disorder

namespace Parisi.TorusProfile.Proofs

open MeasureTheory ProbabilityTheory

private theorem tp_variance_eq (γ : ℝ) (hγ : 0 < γ) :
    NNReal.mk (Real.sqrt γ ^ 2) (sq_nonneg _) * 1 = γ.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ hγ.le]
  exact Real.sq_sqrt hγ.le

private theorem tp_scale_none (p : Parisi.Parameters) :
    MeasurePreserving (fun t : ℝ => Real.sqrt p.γ * t) Parisi.standard
      (gaussianReal 0 p.γ.toNNReal) := by
  have hγ : 0 < p.γ := p.hγ
  unfold Parisi.standard
  refine ⟨measurable_const_mul _, ?_⟩
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt p.γ)
  rw [mul_zero, tp_variance_eq p.γ hγ] at hmap
  exact hmap

private theorem tp_scale_some :
    MeasurePreserving (id : ℝ → ℝ) Parisi.standard Parisi.standard :=
  MeasurePreserving.id Parisi.standard

public theorem tpCoordinate : Parisi.tpCoordinateStatement := by
  intro p d j
  cases j with
  | none => exact tp_scale_none p
  | some _ => exact tp_scale_some

end Parisi.TorusProfile.Proofs
