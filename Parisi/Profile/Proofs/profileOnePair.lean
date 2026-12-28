module
public import Parisi.Profile.Statements.Traces

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory
open Parisi

private lemma replicas_map_eval {V : Type} (G : Law (Spin V)) (a : ℕ) :
    (replicas G).toMeasure.map (fun σ : ℕ → Spin V => σ a) = G.toMeasure := by
  rw [replicas, Measure.coe_toProbabilityMeasure]
  exact Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) a

private lemma measurable_pair {V : Type} (i j : V) :
    Measurable (fun s : Spin V => Parisi.sign (s i) * Parisi.sign (s j)) :=
  ((measurable_of_countable Parisi.sign).comp (measurable_pi_apply i)).mul
    ((measurable_of_countable Parisi.sign).comp (measurable_pi_apply j))

private lemma integrable_pair {V : Type} [Fintype V] (G : Law (Spin V)) (i j : V) :
    Integrable (fun s : Spin V => Parisi.sign (s i) * Parisi.sign (s j)) G.toMeasure :=
  Integrable.of_finite

public theorem profileOnePair : Parisi.profileOnePairStatement := by
  unfold Parisi.profileOnePairStatement
  intro V _ G a i j
  have hE : Measurable (fun σ : ℕ → Spin V => σ a) := measurable_pi_apply a
  have hmap := replicas_map_eval G a
  have hint : Integrable (fun s : Spin V => Parisi.sign (s i) * Parisi.sign (s j))
      ((replicas G).toMeasure.map (fun σ : ℕ → Spin V => σ a)) := by
    rw [hmap]
    exact integrable_pair G i j
  refine ⟨hint.comp_measurable hE, ?_⟩
  have h1 : ∫ σ, Parisi.sign (σ a i) * Parisi.sign (σ a j) ∂(replicas G).toMeasure
      = ∫ s, Parisi.sign (s i) * Parisi.sign (s j)
          ∂((replicas G).toMeasure.map (fun σ : ℕ → Spin V => σ a)) :=
    (integral_map hE.aemeasurable (measurable_pair i j).aestronglyMeasurable).symm
  rw [h1, hmap]
  rfl

end Parisi.Profile.Proofs
