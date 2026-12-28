module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem integral_comp_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {ν : Measure Y} {π : X → Y} (hπ : MeasurePreserving π P ν)
    (f : Y → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂ν = ∫ x, f (π x) ∂P := by
  have h := integral_map (μ := P) hπ.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hπ.map_eq] at h
  exact h

public theorem SensFubini : Parisi.SensFubiniStatement := by
  intro X A B _ _ _ P Q R π L k g hπ hk hg hL hkQ h

  have hfst : MeasurePreserving (Prod.fst : A × B → A)
      (Q.toMeasure.prod R.toMeasure) Q.toMeasure :=
    measurePreserving_fst (μ := Q.toMeasure) (ν := R.toMeasure)
  have hkν : Integrable (fun p : A × B => k p.1) (Q.toMeasure.prod R.toMeasure) :=
    (hfst.integrable_comp hk.aestronglyMeasurable).mpr hkQ
  have hkπ : Integrable (fun z => k (π z).1) P.toMeasure :=
    (hπ.integrable_comp hkν.aestronglyMeasurable).mpr hkν

  have hgπ : Integrable (fun z => g (π z)) P.toMeasure :=
    (hL.sub hkπ).congr (Filter.Eventually.of_forall fun z => (h z).symm)
  have hgν : Integrable g (Q.toMeasure.prod R.toMeasure) :=
    (hπ.integrable_comp hg.aestronglyMeasurable).mp hgπ
  refine ⟨hgν, ?_⟩

  have hk2 : ∫ a, k a ∂Q.toMeasure = ∫ x, k (π x).1 ∂P.toMeasure := by
    rw [integral_comp_mp hfst k hk]
    exact integral_comp_mp hπ (fun p : A × B => k p.1) (hk.comp measurable_fst)
  have hfun : ∫ x, g (π x) ∂P.toMeasure = ∫ x, (L x - k (π x).1) ∂P.toMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  rw [← integral_prod g hgν, integral_comp_mp hπ g hg, hfun,
    integral_sub hL hkπ, hk2]
