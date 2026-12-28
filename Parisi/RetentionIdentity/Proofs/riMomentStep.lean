module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

private lemma varianceAmplitude_riVariance {V : Type} (p : Parisi.Parameters)
    (K : Parisi.Profile V) :
    Parisi.Local.varianceAmplitude (fun _ : V => p.γ) (Parisi.riVariance p K) =
      Parisi.amplitudes p K := by
  funext x
  cases x <;> rfl

public theorem riMomentStep : Parisi.riMomentStepStatement := by
  unfold Parisi.riMomentStepStatement Parisi.riEdgeMomentStatement
  intro hK hPR hSS V _ _ p K i j e he
  unfold Parisi.Contracts.SpinKernelStatement at hK
  obtain ⟨-, -, hC, -⟩ := hK
  have hMeas : Measurable (Parisi.profileKernel p K).realized := (hC V p K).1
  unfold Parisi.riPairRangeStatement at hPR
  unfold Parisi.riSpinSumStatement at hSS
  have hInt : MeasureTheory.Integrable (fun G => Parisi.twoPoint G i j ^ 2)
      (Parisi.profileEnsemble p K).toMeasure := (hPR V p K i j).1
  have hSum := hSS V p K i j e he

  have hMap : (Parisi.profileEnsemble p K).toMeasure =
      MeasureTheory.Measure.map (Parisi.profileKernel p K).realized
        (Parisi.iid (Parisi.Features V)).toMeasure := rfl
  have hInt' : MeasureTheory.Integrable (fun z => Parisi.twoPoint ((Parisi.profileKernel p K).realized z) i j ^ 2)
      (Parisi.iid (Parisi.Features V)).toMeasure := by
    rw [hMap] at hInt
    exact (MeasureTheory.integrable_map_measure hInt.aestronglyMeasurable
      hMeas.aemeasurable).mp hInt
  have hfun : (fun z => (∑ σ, Parisi.Local.spinWeight (Parisi.amplitudes p K) z σ * Parisi.edgeSign σ e) ^ 2) =
      fun z => Parisi.twoPoint ((Parisi.profileKernel p K).realized z) i j ^ 2 := by
    funext z
    rw [hSum z]
  have hpair : Parisi.Local.pairQ p K i j =
      ∫ z, Parisi.twoPoint ((Parisi.profileKernel p K).realized z) i j ^ 2
        ∂(Parisi.iid (Parisi.Features V)).toMeasure := by
    unfold Parisi.Local.pairQ
    rw [hMap]
    have hInt2 : MeasureTheory.Integrable (fun G => Parisi.twoPoint G i j ^ 2)
        (MeasureTheory.Measure.map (Parisi.profileKernel p K).realized
          (Parisi.iid (Parisi.Features V)).toMeasure) := by
      rw [← hMap]
      exact hInt
    exact MeasureTheory.integral_map hMeas.aemeasurable hInt2.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hInt'
  · rw [hpair]
    unfold Parisi.Local.edgeMoment
    rw [varianceAmplitude_riVariance, hfun]

end Parisi.RetentionIdentity.Proofs
