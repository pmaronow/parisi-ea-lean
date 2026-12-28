module
public import Parisi.MixedPairs.Statements.Expectation
public import Parisi.Core.Interface
import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

theorem mixedPairsIntegrability_of_replicas (hr : ReplicasStatement)
    (hb : MixedPairsBoundedIntegralStatement) :
    MixedPairsIntegrabilityStatement := by
  intro V P M f hf
  let κ := fun G : Law (Spin V) => (replicas G).toMeasure
  have hκ : Measurable κ := measurable_subtype_coe.comp (hr.1 (Spin V)).1
  have hi (G : Law (Spin V)) := hb _ (replicas G).toMeasure M f hf
  have hfi : ∀ G, Integrable f (κ G) := fun G => (hi G).1
  let K : ProbabilityTheory.Kernel (Law (Spin V)) (ℕ → Spin V) := ⟨κ, hκ⟩
  have homeas : Measurable fun G => ∫ σ, f σ ∂κ G :=
    (hf.1.stronglyMeasurable.integral_kernel (κ := K)).measurable
  exact ⟨hfi, (hb _ P.toMeasure M (fun G => ∫ σ, f σ ∂κ G)
    ⟨homeas, fun G => (hi G).2⟩).1⟩

theorem mixedPairsSquareAverage_of_integrals (hi : MixedPairsIntegrabilityStatement)
    (hj : MixedPairsSquareIntegralStatement) : MixedPairsSquareAverageStatement := by
  intro V P f g h hf hg hh hpoint
  obtain ⟨hfi, hfo⟩ := hi V P 1 f hf
  obtain ⟨hgi, hgo⟩ := hi V P 1 g hg
  obtain ⟨hhi, hho⟩ := hi V P 4 h hh
  exact hj _ P.toMeasure _ _ _ hfo hgo hho fun G =>
    hj _ (replicas G).toMeasure f g h (hfi G) (hgi G) (hhi G) hpoint

end Parisi
