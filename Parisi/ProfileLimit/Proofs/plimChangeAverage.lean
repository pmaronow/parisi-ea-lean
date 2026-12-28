module
public import Parisi.ProfileLimit.Statements.Sampling

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private lemma plimInner (V : Type) (S : Parisi.Spin V → Parisi.Spin V)
    (F : (ℕ → Parisi.Spin V) → ℝ)
    (hU : Measurable (fun σ : ℕ → Parisi.Spin V => fun i => S (σ i)))
    (hmap : ∀ G : Parisi.Law (Parisi.Spin V),
      (Parisi.replicas G).toMeasure.map (fun σ i => S (σ i)) =
        (Parisi.replicas (G.map S)).toMeasure)
    (G : Parisi.Law (Parisi.Spin V))
    (hF : Integrable F (Parisi.replicas (G.map S)).toMeasure) :
    ∫ σ, F (fun i => S (σ i)) ∂(Parisi.replicas G).toMeasure =
      ∫ σ, F σ ∂(Parisi.replicas (G.map S)).toMeasure := by
  have hF' : AEStronglyMeasurable F
      ((Parisi.replicas G).toMeasure.map (fun σ i => S (σ i))) := by
    rw [hmap G]
    exact hF.aestronglyMeasurable
  rw [← hmap G]
  exact (integral_map hU.aemeasurable hF').symm

public theorem plimChangeAverage : Parisi.plimChangeAverageStatement := by
  unfold Parisi.plimChangeAverageStatement
  intro V P S F _hS hT hU hmap hP hF hInt

  have hPm : P.toMeasure.map (fun G : Parisi.Law (Parisi.Spin V) => G.map S) =
      P.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure hP
    rw [ProbabilityMeasure.toMeasure_map] at h
    exact h

  have hHint : Integrable (fun G : Parisi.Law (Parisi.Spin V) =>
      ∫ σ, F σ ∂(Parisi.replicas G).toMeasure)
      (P.toMeasure.map (fun G : Parisi.Law (Parisi.Spin V) => G.map S)) := by
    rw [hPm]
    exact hInt
  have hHm := hHint.aestronglyMeasurable

  have key : ∫ G, (∫ σ, F (fun i => S (σ i)) ∂(Parisi.replicas G).toMeasure) ∂P.toMeasure
      = ∫ G, (∫ σ, F σ ∂(Parisi.replicas (G.map S)).toMeasure) ∂P.toMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
    exact plimInner V S F hU hmap G (hF (G.map S))

  have step : ∫ G, (∫ σ, F σ ∂(Parisi.replicas G).toMeasure) ∂P.toMeasure
      = ∫ G, (∫ σ, F σ ∂(Parisi.replicas (G.map S)).toMeasure) ∂P.toMeasure := by
    calc ∫ G, (∫ σ, F σ ∂(Parisi.replicas G).toMeasure) ∂P.toMeasure
        = ∫ G, (∫ σ, F σ ∂(Parisi.replicas G).toMeasure)
            ∂(P.toMeasure.map (fun G : Parisi.Law (Parisi.Spin V) => G.map S)) := by
          rw [hPm]
      _ = ∫ G, (∫ σ, F σ ∂(Parisi.replicas (G.map S)).toMeasure) ∂P.toMeasure :=
          integral_map hT.aemeasurable hHm
  exact step.trans key.symm

end Parisi.ProfileLimit.Proofs
