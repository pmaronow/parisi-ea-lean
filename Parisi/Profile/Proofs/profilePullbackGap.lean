module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open MeasureTheory

public theorem profilePullbackGap : Parisi.profilePullbackGapStatement := by
  unfold Parisi.profilePullbackGapStatement
  intro Z A X _ _ _ μ ν ρ a x L D F ha hx hL hD hF h
  have hDa : Integrable (fun z => D (a z)) μ := ha.integrable_comp_of_integrable hD
  have hFx : Integrable (fun z => F (x z)) μ :=
    Integrable.congr (hL.sub hDa) (ae_of_all _ fun z => h z)
  have hFρ : Integrable F ρ := (hx.integrable_comp hF.aestronglyMeasurable).mp hFx
  have hDν : ∫ y, D y ∂ν = ∫ z, D (a z) ∂μ := by
    have hD' : AEStronglyMeasurable D (Measure.map a μ) := by
      rw [ha.map_eq]
      exact hD.aestronglyMeasurable
    rw [← ha.map_eq]
    exact integral_map ha.measurable.aemeasurable hD'
  have hFρint : ∫ y, F y ∂ρ = ∫ z, F (x z) ∂μ := by
    have hF' : AEStronglyMeasurable F (Measure.map x μ) := by
      rw [hx.map_eq]
      exact hF.aestronglyMeasurable
    rw [← hx.map_eq]
    exact integral_map hx.measurable.aemeasurable hF'
  refine ⟨hFρ, ?_⟩
  rw [hDν, hFρint]
  exact (integral_sub hL hDa).symm.trans (integral_congr_ae (ae_of_all _ fun z => h z))

end Parisi.Profile.Proofs
