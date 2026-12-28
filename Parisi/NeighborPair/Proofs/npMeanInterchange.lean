module
public import Parisi.NeighborPair.Statements.Averages

open MeasureTheory

namespace Parisi.NeighborPair.Proofs

private lemma regular_intro {V : Type} (P : Parisi.Ensemble V) (F : (ℕ → Parisi.Spin V) → ℝ)
    (h₁ : Measurable F)
    (h₂ : ∀ G : Parisi.Law (Parisi.Spin V), Integrable F (Parisi.replicas G).toMeasure)
    (h₃ : Measurable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure))
    (h₄ : Integrable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure) P.toMeasure) :
    Parisi.npRegular P F :=
  ⟨h₁, h₂, h₃, h₄⟩

private lemma integral_normalized_sum {V I : Type} (S : Finset I)
    (F : I → (ℕ → Parisi.Spin V) → ℝ) (μ : Measure (ℕ → Parisi.Spin V))
    (h : ∀ i ∈ S, Integrable (F i) μ) :
    ∫ σ, (∑ i ∈ S, F i σ) / (S.card : ℝ) ∂μ =
      (∑ i ∈ S, ∫ σ, F i σ ∂μ) / (S.card : ℝ) := by
  rw [integral_div, integral_finsetSum S h]

public theorem npMeanInterchange : Parisi.npMeanInterchangeStatement := by
  unfold Parisi.npMeanInterchangeStatement
  intro V I P S F _hS hF
  dsimp only
  have h₁ : ∀ i ∈ S, Measurable (F i) := fun i hi => (hF i hi).1
  have h₂ : ∀ i ∈ S, ∀ G : Parisi.Law (Parisi.Spin V),
      Integrable (F i) (Parisi.replicas G).toMeasure :=
    fun i hi => (hF i hi).2.1
  have h₃ : ∀ i ∈ S, Measurable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F i σ ∂(Parisi.replicas G).toMeasure) :=
    fun i hi => (hF i hi).2.2.1
  have h₄ : ∀ i ∈ S, Integrable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F i σ ∂(Parisi.replicas G).toMeasure) P.toMeasure :=
    fun i hi => (hF i hi).2.2.2

  have hinner : (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, (∑ i ∈ S, F i σ) / (S.card : ℝ) ∂(Parisi.replicas G).toMeasure) =
      fun G => (∑ i ∈ S, ∫ σ, F i σ ∂(Parisi.replicas G).toMeasure) / (S.card : ℝ) := by
    funext G
    exact integral_normalized_sum S F (Parisi.replicas G).toMeasure (fun i hi => h₂ i hi G)
  have hmeas : Measurable (fun σ => (∑ i ∈ S, F i σ) / (S.card : ℝ)) :=
    Measurable.div_const (Finset.measurable_fun_sum S h₁) _
  have hint : ∀ G : Parisi.Law (Parisi.Spin V),
      Integrable (fun σ => (∑ i ∈ S, F i σ) / (S.card : ℝ)) (Parisi.replicas G).toMeasure :=
    fun G => (integrable_finsetSum S (fun i hi => h₂ i hi G)).div_const _
  have hmeasInner : Measurable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, (∑ i ∈ S, F i σ) / (S.card : ℝ) ∂(Parisi.replicas G).toMeasure) := by
    rw [hinner]
    exact Measurable.div_const (Finset.measurable_fun_sum S h₃) _
  have hintInner : Integrable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, (∑ i ∈ S, F i σ) / (S.card : ℝ) ∂(Parisi.replicas G).toMeasure) P.toMeasure := by
    rw [hinner]
    exact (integrable_finsetSum S h₄).div_const _
  refine ⟨regular_intro P _ hmeas hint hmeasInner hintInner, ?_⟩
  have havg : Parisi.average P (fun σ => (∑ i ∈ S, F i σ) / (S.card : ℝ)) =
      ∫ G, (∑ i ∈ S, ∫ σ, F i σ ∂(Parisi.replicas G).toMeasure) / (S.card : ℝ)
        ∂P.toMeasure :=
    congrArg (fun f : Parisi.Law (Parisi.Spin V) → ℝ => ∫ G, f G ∂P.toMeasure) hinner
  rw [havg, integral_div, integral_finsetSum S h₄]
  rfl

end Parisi.NeighborPair.Proofs
