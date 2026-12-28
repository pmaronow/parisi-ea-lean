module
public import Parisi.WindowWeights.Statements.Integrals

namespace Parisi.WindowWeights.Proofs

open MeasureTheory

public theorem wwIntegralPairs : Parisi.wwIntegralPairsStatement := by
  intro V Ω _ _ μ w f hm hi
  have hterm : ∀ y z, Integrable (fun s => w y * w z * f y z s) μ :=
    fun y z => (hi y z).const_mul (w y * w z)
  have hrow : ∀ y, Integrable (fun s => ∑ z, w y * w z * f y z s) μ :=
    fun y => integrable_finsetSum Finset.univ (fun z _ => hterm y z)
  have hsum : Integrable (fun s => ∑ y, ∑ z, w y * w z * f y z s) μ :=
    integrable_finsetSum Finset.univ (fun y _ => hrow y)
  have hmeas : Measurable (fun s => ∑ y, ∑ z, w y * w z * f y z s) :=
    Finset.measurable_sum Finset.univ (fun y _ =>
      Finset.measurable_sum Finset.univ (fun z _ => measurable_const.mul (hm y z)))
  refine ⟨hmeas, hsum, ?_⟩
  show ∫ s, (∑ y, ∑ z, w y * w z * f y z s) ∂μ = _
  rw [integral_finsetSum Finset.univ (fun y _ => hrow y)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [integral_finsetSum Finset.univ (fun z _ => hterm y z)]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact integral_const_mul _ _

end Parisi.WindowWeights.Proofs
