module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

open Filter Topology

private lemma natCast_sqrt_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma caErr_tendsto_zero (p : Parisi.Parameters) (C : ℝ) :
    Tendsto (fun n : ℕ => 4 * Real.exp (2 * p.t * C) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
  Filter.Tendsto.div_atTop tendsto_const_nhds natCast_sqrt_tendsto_atTop

public theorem caDecay : Parisi.caDecayStatement := by
  intro p C
  exact caErr_tendsto_zero p C

end Parisi.CavityApproximation.Proofs
