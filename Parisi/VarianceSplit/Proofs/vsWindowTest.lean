module
public import Parisi.VarianceSplit.Statements.Limits

namespace Parisi.VarianceSplit.Proofs

open MeasureTheory Filter Topology

private def windowTestMap {k : ℕ} (g : C(Parisi.Arr, ℝ)) (i : Fin k) :
    C(Fin k → Parisi.Arr, ℝ) :=
  ⟨fun R => g (R i), g.continuous.comp (continuous_apply i)⟩

private lemma diag_integral {k : ℕ} (Λ : Parisi.Law Parisi.Arr) (g : C(Parisi.Arr, ℝ))
    (i : Fin k) :
    ∫ R, windowTestMap g i R ∂(Parisi.diagLaw k Λ).toMeasure =
      ∫ R, g R ∂Λ.toMeasure := by
  have hφ : Measurable (fun (R : Parisi.Arr) (_ : Fin k) => R) :=
    Measurable.of_eval fun _ => measurable_id
  have hf : StronglyMeasurable (fun R : Fin k → Parisi.Arr => g (R i)) :=
    (g.continuous.comp (continuous_apply i)).stronglyMeasurable
  show ∫ R, g (R i) ∂(Λ.toMeasure.map fun (x : Parisi.Arr) (_ : Fin k) => x) =
      ∫ R, g R ∂Λ.toMeasure
  exact integral_map_of_stronglyMeasurable hφ hf

public theorem vsWindowTest : Parisi.vsWindowTestStatement := by
  intro S _ P k A Λ hJ i g z _hint hz
  have key := hJ (windowTestMap g i)
  rw [diag_integral Λ g i] at key
  have h2 : ∀ d, Parisi.average (P d)
      (fun σ => windowTestMap g i (fun j => Parisi.window (A d j) σ)) =
        ∫ G, z d G ∂(P d).toMeasure := by
    intro d
    unfold Parisi.average
    refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
    exact (hz d G).symm
  exact Tendsto.congr h2 key

end Parisi.VarianceSplit.Proofs

public theorem Parisi.vsWindowTest : Parisi.vsWindowTestStatement :=
  Parisi.VarianceSplit.Proofs.vsWindowTest
