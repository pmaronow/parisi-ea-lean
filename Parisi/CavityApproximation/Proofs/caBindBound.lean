module
public import Parisi.CavityApproximation.Statements.Kernel

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma caBind_ae_fibre_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Parisi.Law X) (k : X → Measure Y) (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (b : ℝ)
    (hae : ∀ᵐ x ∂P.toMeasure, Integrable f (k x) ∧ (∫ y, f y ∂k x) ≤ b) :
    ∀ᵐ x ∂P.toMeasure, (∫⁻ y, ENNReal.ofReal (f y) ∂k x) ≤ ENNReal.ofReal b := by
  filter_upwards [hae] with x hx
  obtain ⟨hi, hle⟩ := hx
  have hnn : 0 ≤ᵐ[k x] f := Filter.Eventually.of_forall hf0
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact ENNReal.ofReal_le_ofReal hle

private lemma caBind_lintegral_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Parisi.Law X) (k : X → Measure Y) (hk : Measurable k)
    (f : Y → ℝ) (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (b : ℝ)
    (hae : ∀ᵐ x ∂P.toMeasure, Integrable f (k x) ∧ (∫ y, f y ∂k x) ≤ b) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂(P.toMeasure.bind k) ≤ ENNReal.ofReal b := by
  have hmeas : Measurable (fun y => ENNReal.ofReal (f y)) := hf.ennreal_ofReal
  rw [Measure.lintegral_bind hk.aemeasurable hmeas.aemeasurable]
  have hconst : ∫⁻ _x, ENNReal.ofReal b ∂P.toMeasure = ENNReal.ofReal b := by
    rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f y) ∂k x ∂P.toMeasure
      ≤ ∫⁻ _x, ENNReal.ofReal b ∂P.toMeasure :=
        lintegral_mono_ae (caBind_ae_fibre_le P k f hf0 b hae)
    _ = ENNReal.ofReal b := hconst

public theorem caBindBound : Parisi.caBindBoundStatement := by
  intro X Y _ _ P k hk _ f hf hf0 b hb hae
  have hfl : ∫⁻ y, ENNReal.ofReal (f y) ∂(P.toMeasure.bind k) ≤ ENNReal.ofReal b :=
    caBind_lintegral_le P k hk f hf hf0 b hae
  have hnn : 0 ≤ᵐ[P.toMeasure.bind k] f := Filter.Eventually.of_forall hf0
  have hfin : HasFiniteIntegral f (P.toMeasure.bind k) := by
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact lt_of_le_of_lt hfl ENNReal.ofReal_lt_top
  refine ⟨⟨hf.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hb hfl

end Parisi.CavityApproximation.Proofs
