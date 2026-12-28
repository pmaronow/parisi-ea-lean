module
public import Parisi.Profile.Statements.Kernels

namespace Parisi.Profile.Proofs

open MeasureTheory

public theorem profileBindProd : Parisi.profileBindProdStatement := by
  intro A B Y _ _ _ μ ρ _ _ k hk
  have hf : Measurable (Function.uncurry fun (a : A) (b : B) => k (a, b)) := hk
  have hg : Measurable (fun a : A => ρ.bind (fun b : B => k (a, b))) :=
    Measurable.measurable_bind_left hf
  have h1 : AEMeasurable k (μ.prod ρ) := hk.aemeasurable
  have h2 : AEMeasurable (fun a : A => ρ.bind (fun b : B => k (a, b))) μ := hg.aemeasurable
  ext s hs
  have hks : Measurable fun p : A × B => k p s := (Measure.measurable_coe hs).comp hk
  have hsec : ∀ a : A, Measurable fun b : B => k (a, b) := fun a => hk.comp measurable_prodMk_left
  rw [Measure.bind_apply hs h1, Measure.bind_apply hs h2, lintegral_prod _ hks.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply hs (hsec a).aemeasurable]

end Parisi.Profile.Proofs
