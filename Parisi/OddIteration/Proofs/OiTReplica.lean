module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open MeasureTheory

private lemma oiTRep_toMeasure {X : Type} [MeasurableSpace X] (G : Parisi.Law X) :
    (Parisi.replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl

private lemma oiTRep_pi_real_singleton {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (I : Finset ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (τ : ↥I → X) :
    (Measure.pi fun _ : ↥I => μ).real {τ} = ∏ i : ↥I, μ.real {τ i} := by
  have hset : ({τ} : Set (↥I → X)) = Set.univ.pi fun i => {τ i} := by
    ext s
    simp [funext_iff]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [measureReal_def]

private lemma oiTRep_integral_eq {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (I : Finset ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (u : (↥I → X) → ℝ) :
    ∫ σ : ℕ → X, u (fun a : ↥I => σ a.val) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∑ τ : ↥I → X, (∏ i : ↥I, μ.real {τ i}) • u τ := by
  have hm : Measurable (I.restrict : (ℕ → X) → (↥I → X)) := Finset.measurable_restrict I
  calc ∫ σ : ℕ → X, u (fun a : ↥I => σ a.val) ∂(Measure.infinitePi fun _ : ℕ => μ)
      = ∫ τ, u τ ∂((Measure.infinitePi fun _ : ℕ => μ).map I.restrict) :=
        (integral_map hm.aemeasurable (measurable_of_finite u).aestronglyMeasurable).symm
    _ = ∫ τ, u τ ∂(Measure.pi fun _ : ↥I => μ) := by
        rw [Measure.infinitePi_map_restrict]
    _ = ∑ τ : ↥I → X, (Measure.pi fun _ : ↥I => μ).real {τ} • u τ :=
        integral_fintype Integrable.of_finite
    _ = ∑ τ : ↥I → X, (∏ i : ↥I, μ.real {τ i}) • u τ :=
        Finset.sum_congr rfl fun τ _ => by rw [oiTRep_pi_real_singleton]

private lemma oiTRep_measurable_real_singleton {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : X) :
    Measurable fun G : Parisi.Law X => G.toMeasure.real {s} := by
  simp only [measureReal_def]
  exact ((Measure.measurable_coe (measurableSet_singleton s)).comp
    measurable_subtype_coe).ennreal_toReal

private lemma oiTRep_measurable_sum {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (I : Finset ℕ) (u : (↥I → X) → ℝ) :
    Measurable fun G : Parisi.Law X =>
      ∑ τ : ↥I → X, (∏ i : ↥I, G.toMeasure.real {τ i}) • u τ :=
  Finset.measurable_sum _ fun τ _ =>
    (Finset.measurable_prod _ fun i _ => oiTRep_measurable_real_singleton (τ i)).smul_const
      (u τ)

public theorem OiTReplica : Parisi.oiTReplicaStatement := by
  unfold Parisi.oiTReplicaStatement
  intro d L I u
  have hk : (fun G : Parisi.Law (Parisi.Spin (Parisi.Torus d L)) =>
      ∫ σ : Parisi.Spatial.Config d L, u (fun a => σ a.val) ∂(Parisi.replicas G).toMeasure) =
      fun G => ∑ τ : ↥I → Parisi.Spin (Parisi.Torus d L),
        (∏ i : ↥I, G.toMeasure.real {τ i}) • u τ := by
    funext G
    rw [oiTRep_toMeasure]
    exact oiTRep_integral_eq I G.toMeasure u
  rw [hk]
  exact oiTRep_measurable_sum I u

end Parisi.OddIteration.Proofs
