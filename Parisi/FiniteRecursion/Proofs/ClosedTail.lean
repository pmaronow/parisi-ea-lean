module
public import Parisi.FiniteRecursion.Statements.Closure

@[expose] public section
noncomputable section
open MeasureTheory Set Topology
open Parisi Parisi.Cascade
namespace Parisi.FiniteRecursion.Proofs

private theorem tailSet_isClosed (p : Parameters) (h : ℝ)
    (hC : Parisi.FiniteRecursion.CavityContinuousStatement)
    (hM : Parisi.FiniteRecursion.MomentContinuousStatement) :
    IsClosed {ν : OrderLaw |
      cavityI p (rpc ν) h - h - p.t / 2 * (1 - moment ν 1) ∈
        Icc 0 (Real.exp (2 * p.t - 2 * h))} := by
  have h1 : Continuous (fun ν : OrderLaw => cavityI p (rpc ν) h) := hC p h
  have h2 : Continuous (fun ν : OrderLaw => moment ν 1) := hM
  have hf : Continuous (fun ν : OrderLaw =>
      cavityI p (rpc ν) h - h - p.t / 2 * (1 - moment ν 1)) :=
    (h1.sub continuous_const).sub (continuous_const.mul (continuous_const.sub h2))
  exact isClosed_Icc.preimage hf

public theorem ClosedTail : Parisi.FiniteRecursion.ClosedTailStatement := by
  intro hA hC hM hT p ν h
  have hdense : Dense {μ : OrderLaw | finiteLaw μ} := hA.1
  have hsub : {μ : OrderLaw | finiteLaw μ} ⊆
      {μ : OrderLaw | cavityI p (rpc μ) h - h - p.t / 2 * (1 - moment μ 1) ∈
        Icc 0 (Real.exp (2 * p.t - 2 * h))} := by
    intro μ hμ
    obtain ⟨r, q, hq⟩ := hA.2.1 μ hμ
    exact hT p μ r q hq h
  have hcl := (tailSet_isClosed p h hC hM).closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ ν)

end Parisi.FiniteRecursion.Proofs
