module
public import Parisi.ExchangeScore.Statements.Tree

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory ProbabilityTheory

private theorem measurable_replica_integral {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] (hrep : Measurable (Parisi.replicas (X := X)))
    {f : Ω → Parisi.Law X} (hf : Measurable f) {U : (ℕ → X) → ℝ} (hU : Measurable U) :
    Measurable (fun ω => ∫ σ, U σ ∂(Parisi.replicas (f ω)).toMeasure) := by
  let κ : Kernel Ω (ℕ → X) :=
    ⟨fun ω => (Parisi.replicas (f ω)).toMeasure,
      measurable_subtype_coe.comp (hrep.comp hf)⟩
  exact (hU.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private theorem abs_integral_replica_le {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    {U : (ℕ → X) → ℝ} {M : ℝ} (hM : ∀ σ, |U σ| ≤ M) :
    |∫ σ, U σ ∂(Parisi.replicas G).toMeasure| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := (Parisi.replicas G).toMeasure)
    (f := U) (C := M) (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hM σ)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

public theorem XsSample : Parisi.XsSampleStatement := by
  unfold Parisi.XsSampleStatement
  intro hr p d L hfacts hamb K i B U hU
  unfold Parisi.Contracts.ReplicasStatement at hr
  unfold Parisi.Spatial.auxFacts at hfacts
  unfold Parisi.xsNice at hU
  obtain ⟨-, -, -, -, -, hcond, -, -⟩ := hfacts
  obtain ⟨hUm, ⟨M, hM0, hMbd⟩, -⟩ := hU
  have hrep : Measurable (Parisi.replicas (X := Parisi.Spin (Parisi.Torus d L))) :=
    (hr.1 (Parisi.Spin (Parisi.Torus d L))).1
  have hcP : Measurable ((Parisi.Spatial.auxSpin p K (Parisi.Spatial.amp d L i ∅)).conditionPlus B) :=
    (hcond K (Parisi.Spatial.amp d L i ∅) B).1
  have hmeas : Measurable (Parisi.xsSample p K i B U) :=
    measurable_replica_integral hrep hcP hUm
  unfold Parisi.xsSampleOK
  refine ⟨hmeas, ?_, M, hM0, ?_⟩
  · refine Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    exact abs_integral_replica_le _ hMbd
  · intro ω
    exact abs_integral_replica_le _ hMbd

end Parisi.ExchangeScore.Proofs
