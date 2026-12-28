module
public import Parisi.SpectralMoments.Statements.Replicas

namespace Parisi.SpectralMoments.Proofs

open MeasureTheory

public theorem SmIntegrate : Parisi.SmIntegrateStatement := by
  intro Ω J _ _ μ q hq f
  have hmeas : ∀ t : J, Measurable (fun ω => q ω t * f t) :=
    fun t => (hq t).1.mul_const (f t)
  have hint : ∀ t : J, Integrable (fun ω => q ω t * f t) μ :=
    fun t => (hq t).2.mul_const (f t)
  refine ⟨Finset.measurable_sum Finset.univ (fun t _ => hmeas t), ?_, ?_⟩
  · exact integrable_finsetSum Finset.univ (fun t _ => hint t)
  · rw [integral_finsetSum Finset.univ (fun t _ => hint t)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    exact integral_mul_const (f t) (fun ω => q ω t)

end Parisi.SpectralMoments.Proofs
