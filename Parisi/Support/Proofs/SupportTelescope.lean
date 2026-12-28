module
public import Parisi.Support.Statements.Harmonic

namespace Parisi.Support.Proofs

private theorem telescope_sum (a : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (a (i + 1) - a (i + 1 + 1)) = a 1 - a (M + 1) :=
  Finset.sum_range_sub' (fun i => a (i + 1)) M

public theorem SupportTelescope : Parisi.SupportTelescopeStatement := by
  intro a c ha1 hnn hc M
  have hsum : ∑ i ∈ Finset.range M, c * (1 / ((i : ℝ) + 1))
      ≤ ∑ i ∈ Finset.range M, (a (i + 1) - a (i + 1 + 1)) :=
    Finset.sum_le_sum (fun i _ => hc i)
  rw [telescope_sum] at hsum
  rw [Finset.mul_sum]
  linarith [hnn (M + 1)]

end Parisi.Support.Proofs

public theorem Parisi.SupportTelescope : Parisi.SupportTelescopeStatement :=
  Parisi.Support.Proofs.SupportTelescope
