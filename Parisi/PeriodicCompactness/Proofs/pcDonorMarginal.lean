module
public import Parisi.PeriodicCompactness.Statements.Limits

namespace Parisi.PeriodicCompactness.Proofs

open MeasureTheory Filter Topology

private theorem succ_comp_strictMono {u : ℕ → ℕ} (hu : StrictMono u) :
    StrictMono (fun m => u m + 1) :=
  fun _ _ h => Nat.add_lt_add_right (hu h) 1

private theorem isPeriodicLimit_of_converges (p : Parisi.Parameters) (d : Parisi.Dim)
    (hAdm : SpinGlass.IsAdmissible (Parisi.pcK d) (Parisi.pcB d))
    {u : ℕ → ℕ} (hu : StrictMono u) {Q : SpinGlass.JointLaw d.val}
    (hconv : Parisi.pcConverges p d u Q) :
    SpinGlass.IsPeriodicLimit (Parisi.pcK d) p.t p.γ Q := by
  unfold Parisi.pcConverges at hconv
  refine ⟨Parisi.pcB d, hAdm, fun m => u m + 1, succ_comp_strictMono hu, fun f => ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f

public theorem pcDonorMarginal : Parisi.pcDonorMarginalStatement := by
  unfold Parisi.pcDonorMarginalStatement
  intro p d hAdm u Q hu hconv
  exact SpinGlass.periodicLimit_disorder_marginal
    (K := Parisi.pcK d) (t := p.t) (γ := p.γ) (L := Q)
    (isPeriodicLimit_of_converges p d hAdm hu hconv)

end Parisi.PeriodicCompactness.Proofs
