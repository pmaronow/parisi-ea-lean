module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

public theorem faAverage : Parisi.faAverageStatement := by
  unfold Parisi.faAverageStatement
  intro V _ _ p K Q f hJ hfb hGb
  obtain ⟨hR, _, κ, hκM, hκ, hQ⟩ := hJ
  have := hκM
  obtain ⟨hfm, B, hB⟩ := hfb
  have hGm : Measurable (fun G : Law (Spin V) => ∫ σ, f σ ∂(replicas G).toMeasure) := hGb.1
  have hf : Measurable (fun ω : FaSample V => f ω.2) := hfm.comp measurable_snd
  have hint : Integrable (fun ω : FaSample V => f ω.2) Q.toMeasure :=
    Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        show ‖f ω.2‖ ≤ B
        rw [Real.norm_eq_abs]
        exact hB _)
  have hint' := hint
  rw [hQ] at hint'
  have h2 : (∫ ω, f ω.2 ∂Q.toMeasure) =
      ∫ z, (∫ σ, f σ ∂(replicas ((profileKernel p K).realized z)).toMeasure)
        ∂(iid (Features V)).toMeasure := by
    rw [hQ, Measure.integral_compProd hint']
    simp only [hκ]
  have hmap : (profileEnsemble p K).toMeasure =
      (iid (Features V)).toMeasure.map (profileKernel p K).realized := by
    unfold profileEnsemble SpinKernel.ensemble
    rfl
  have hpush : (∫ z, (∫ σ, f σ ∂(replicas ((profileKernel p K).realized z)).toMeasure)
        ∂(iid (Features V)).toMeasure) =
      ∫ G, (∫ σ, f σ ∂(replicas G).toMeasure) ∂(profileEnsemble p K).toMeasure := by
    rw [hmap]
    exact (integral_map hR.aemeasurable hGm.aestronglyMeasurable).symm
  exact ⟨hint, h2.trans (hpush.trans rfl)⟩

end Parisi.Factor.Proofs
