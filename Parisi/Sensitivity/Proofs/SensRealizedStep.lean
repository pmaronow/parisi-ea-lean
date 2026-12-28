module
public import Parisi.Sensitivity.Statements.Energy

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace Parisi.Sensitivity.Proofs

open Parisi

private theorem sensLawSq_realized {V : Type} [Fintype V] [DecidableEq V]
    (hK : Parisi.Contracts.SpinKernelStatement) (hF : SensFiniteLawStatement)
    (p : Parameters) (K : Profile V) (j : Features V) (z : Noise V) :
    sensLawSq j ((profileKernel p K).realized z) = sensMag (amplitudes p K) j z ^ 2 := by
  have h : (∫ σ, feature σ j ∂(boltzmann (amplitudeEnergy (amplitudes p K) z)).toMeasure) =
      sensThermal (amplitudes p K) z (fun σ => feature σ j) :=
    hF hK V (amplitudes p K) z (fun σ => feature σ j)
  show (∫ σ, feature σ j ∂(boltzmann (amplitudeEnergy (amplitudes p K) z)).toMeasure) ^ 2 =
    sensMag (amplitudes p K) j z ^ 2
  rw [h]
  rfl

public theorem SensRealizedStep : Parisi.SensRealizedStepStatement := by
  intro hS hF hL hK p V _ _ K j
  have hmeas : Measurable (sensLawSq j) := (hL hS V j).1
  have hR : Measurable (profileKernel p K).realized := by
    unfold Parisi.Contracts.SpinKernelStatement at hK
    exact (hK.2.2.1 V p K).1
  have hpt : ∀ z : Noise V, sensLawSq j ((profileKernel p K).realized z) =
      sensMag (amplitudes p K) j z ^ 2 :=
    fun z => sensLawSq_realized hK hF p K j z
  show ∫ G, sensLawSq j G ∂(((iid (Features V)).map (profileKernel p K).realized)).toMeasure =
    sensQ (amplitudes p K) j
  rw [ProbabilityMeasure.toMeasure_map, integral_map hR.aemeasurable hmeas.aestronglyMeasurable]
  congr 1
  funext z
  exact hpt z

end Parisi.Sensitivity.Proofs
