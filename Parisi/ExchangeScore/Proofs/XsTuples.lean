module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private lemma measurable_sampleAt_fin {X : Type} [MeasurableSpace X] {n : ℕ} (e : Fin n → ℕ) :
    Measurable (fun σ : ℕ → X => Parisi.sampleAt σ e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

private lemma first_eq_extend_sample {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (U : Parisi.Spatial.Test d L) (hU : Parisi.Spatial.First n U)
    (σ : Parisi.Spatial.Config d L) :
    U σ = U (Parisi.xsExtend (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ)))) := by
  refine hU _ _ fun i hi => ?_
  simp [Parisi.xsExtend, Parisi.sampleAt, hi]

private lemma pi_real_singleton_eq {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (q : X → ℝ) (hq : ∀ x, μ.real {x} = q x) (c : Fin n → X) :
    (Measure.pi fun _ : Fin n => μ).real {c} = ∏ a, q (c a) := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← measureReal_def, hq]

public theorem XsTuples : Parisi.XsTuplesStatement := by
  intro hR d L B hB H n U hU
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hinj : Function.Injective (fun i : Fin n => (i : ℕ)) := Fin.val_injective

  have hpi := (hR.1 (Parisi.XsSpin d L)).2 (Parisi.xsCond B H) n (fun i : Fin n => (i : ℕ)) hinj
  have hVm : Measurable (fun c : Fin n → Parisi.XsSpin d L => U (Parisi.xsExtend c)) :=
    measurable_of_finite _
  have hsm := measurable_sampleAt_fin (X := Parisi.XsSpin d L) (fun i : Fin n => (i : ℕ))
  have hmass : ∀ c : Fin n → Parisi.XsSpin d L,
      (Measure.pi fun _ : Fin n => (Parisi.xsCond B H).toMeasure).real {c}
        = ∏ a, Parisi.xsQ B H (c a) :=
    fun c => pi_real_singleton_eq (Parisi.xsCond B H).toMeasure (Parisi.xsQ B H)
      (fun x => (hB H).2 x) c
  calc Parisi.xsMean (Parisi.xsCond B H) U
      = ∫ σ, U (Parisi.xsExtend (Parisi.sampleAt σ (fun i : Fin n => (i : ℕ))))
          ∂(Parisi.replicas (Parisi.xsCond B H)).toMeasure := by
        unfold Parisi.xsMean
        congr 1
        funext σ
        exact first_eq_extend_sample U hU σ
    _ = ∫ c, U (Parisi.xsExtend c)
          ∂((Parisi.replicas (Parisi.xsCond B H)).toMeasure.map
              (fun σ => Parisi.sampleAt σ (fun i : Fin n => (i : ℕ)))) :=
        (integral_map hsm.aemeasurable hVm.aestronglyMeasurable).symm
    _ = ∫ c, U (Parisi.xsExtend c)
          ∂(Measure.pi fun _ : Fin n => (Parisi.xsCond B H).toMeasure) := by
        rw [← ProbabilityMeasure.toMeasure_map, hpi]
    _ = ∑ c, (Measure.pi fun _ : Fin n => (Parisi.xsCond B H).toMeasure).real {c} •
          U (Parisi.xsExtend c) :=
        integral_fintype Integrable.of_finite
    _ = ∑ c : Fin n → Parisi.XsSpin d L, U (Parisi.xsExtend c) * ∏ a, Parisi.xsQ B H (c a) :=
        Finset.sum_congr rfl fun c _ => by rw [hmass c, smul_eq_mul, mul_comm]

end Parisi.ExchangeScore.Proofs
