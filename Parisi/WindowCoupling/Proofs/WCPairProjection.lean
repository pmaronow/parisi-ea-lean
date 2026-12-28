module
public import Parisi.WindowCoupling.Statements.Labels

namespace Parisi.WindowCoupling.Proofs

open MeasureTheory

private lemma wcSampleAt_measurable (V : Type) (e : Fin 2 → ℕ) :
    Measurable (fun σ : ℕ → Parisi.Spin V => Parisi.sampleAt σ e) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

private lemma wcPairTest_measurable (V : Type) [Fintype V] (F : Parisi.Spin V → Parisi.Spin V → ℝ) :
    Measurable (fun τ : Fin 2 → Parisi.Spin V => F (τ 0) (τ 1)) :=
  measurable_of_finite _

private lemma wcPairTest_integrable (V : Type) [Fintype V] (F : Parisi.Spin V → Parisi.Spin V → ℝ)
    (μ : Measure (Fin 2 → Parisi.Spin V)) [IsFiniteMeasure μ] :
    Integrable (fun τ : Fin 2 → Parisi.Spin V => F (τ 0) (τ 1)) μ :=
  Integrable.of_finite

public theorem WCPairProjection : Parisi.WCPairProjectionStatement := by
  intro V _ G e h F

  rw [ProbabilityMeasure.toMeasure_map] at h
  have hφ := wcSampleAt_measurable V e
  have hH := wcPairTest_measurable V F
  have key :
      (∫ σ, F (σ (e 0)) (σ (e 1)) ∂(Parisi.replicas G).toMeasure) =
        ∫ τ : Fin 2 → Parisi.Spin V, F (τ 0) (τ 1)
          ∂((Parisi.replicas G).toMeasure.map (fun σ => Parisi.sampleAt σ e)) :=
    (integral_map hφ.aemeasurable hH.aestronglyMeasurable).symm
  refine ⟨hφ, wcPairTest_integrable V F (Measure.pi (fun _ : Fin 2 => G.toMeasure)), ?_⟩
  rw [key, h]

end Parisi.WindowCoupling.Proofs
