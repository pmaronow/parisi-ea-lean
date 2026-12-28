module
public import Parisi.FiniteRecursion.Statements.Scalar
public import Parisi.Vendor.Scalar.SKMB.FRSB.PotentialMeasureContinuity

set_option autoImplicit false

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Filter Set Topology Parisi.FiniteRecursion

private theorem scalarPotential_zero_continuousAt (β h : ℝ) (ν : OrderLaw) :
    ContinuousAt (fun μ : OrderLaw => Paper.parisiPotential β μ (0, h)) ν := by
  have hν : Tendsto (fun μ : OrderLaw => μ) (𝓝 ν) (𝓝 ν) := tendsto_id
  have hU := FRSB.tendstoUniformlyOn_parisiPotential_of_weak β ν (fun μ : OrderLaw => μ) hν
  have hmem : ((0 : ℝ), h) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  exact hU.tendsto_at hmem

public theorem ScalarWeak : Parisi.FiniteRecursion.ScalarWeakStatement := by
  unfold Parisi.FiniteRecursion.ScalarWeakStatement
  intro p h
  refine continuous_iff_continuousAt.2 fun ν => ?_
  exact continuousAt_const.add (scalarPotential_zero_continuousAt (Real.sqrt p.t) h ν)

end Parisi.FiniteRecursion.Proofs
