module
public import Parisi.PinSeries.Statements.Basics

open MeasureTheory
namespace Parisi.PinSeries.Proofs

private lemma pi_real_singleton {T : Type} [MeasurableSpace T] {n : ℕ}
    (μ : Measure T) [IsProbabilityMeasure μ] (v : Fin n → T) :
    (Measure.pi fun _ : Fin n => μ).real {v} = ∏ j, μ.real {v j} := by
  simp only [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]

private lemma sampleAt_measurable {X : Type} [MeasurableSpace X] {n : ℕ} (e : Fin n → ℕ) :
    Measurable (fun σ : ℕ → X => Parisi.sampleAt σ e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

public theorem PsTupleLaw : Parisi.PsTupleLawStatement := by
  unfold Parisi.PsTupleLawStatement Parisi.PsTupleStatement
  intro hR d L n U hU G
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hinj : Function.Injective (fun j : Fin n => j.val) := by
    intro a b h
    exact Fin.ext h
  have hpush := (hR.1 (Spin (Torus d L))).2 G n (fun j : Fin n => j.val) hinj

  let F : (Fin n → Spin (Torus d L)) → ℝ := fun s => U (Parisi.Spatial.fill n s)
  have hF : ∀ σ : ℕ → Spin (Torus d L),
      U σ = F (Parisi.sampleAt σ (fun j : Fin n => j.val)) := by
    intro σ
    refine hU σ _ (fun i hi => ?_)
    simp [Parisi.Spatial.fill, Parisi.sampleAt, hi]
  have hmeas : Measurable (fun σ : ℕ → Spin (Torus d L) =>
      Parisi.sampleAt σ (fun j : Fin n => j.val)) :=
    sampleAt_measurable _
  have hFm : Measurable F := measurable_of_finite F
  have key : ∫ σ, U σ ∂(Parisi.replicas G).toMeasure =
      ∫ s, F s ∂(Measure.pi fun _ : Fin n => G.toMeasure) := by
    rw [← hpush, ProbabilityMeasure.toMeasure_map,
      integral_map hmeas.aemeasurable hFm.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => hF σ)
  unfold Parisi.psEval
  rw [key, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, pi_real_singleton, mul_comm]

end Parisi.PinSeries.Proofs
