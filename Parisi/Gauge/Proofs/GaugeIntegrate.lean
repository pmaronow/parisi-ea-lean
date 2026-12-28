module
public import Parisi.Gauge.Statements.Measures
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Parisi.Gauge.Proofs

open MeasureTheory
open scoped ENNReal
open Local

private lemma gaugeLikelihood_pos_cont {V : Type} [Fintype V] [DecidableEq V]
    {a : Noise V} (reg : gaugeRegular a) (t : Option (Spin V)) :
    (∀ z, 0 < gaugeLikelihood a t z) ∧ Continuous (gaugeLikelihood a t) := by
  obtain ⟨-, hcont, hpos, -⟩ := reg
  cases t with
  | none =>
    exact ⟨fun z => (hpos z _).1, hcont _⟩
  | some τ =>
    refine ⟨fun z => ?_, ?_⟩
    · show 0 < spinWeight a z _ * spinWeight a z τ
      exact mul_pos (hpos z _).1 (hpos z τ).1
    · show Continuous fun z => spinWeight a z _ * spinWeight a z τ
      exact (hcont _).mul (hcont τ)

public theorem GaugeIntegrate : Parisi.GaugeIntegrateStatement := by
  unfold Parisi.GaugeIntegrateStatement
  intro V _ _ a reg t f hf
  obtain ⟨hpos, hcont⟩ := gaugeLikelihood_pos_cont reg t
  have hmeas : Measurable (fun z => ENNReal.ofReal (gaugeLikelihood a t z)) :=
    hcont.measurable.ennreal_ofReal
  have hlt : ∀ᵐ z ∂(iid (Features V)).toMeasure,
      ENNReal.ofReal (gaugeLikelihood a t z) < ∞ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hnn : ∀ z, ENNReal.toReal (ENNReal.ofReal (gaugeLikelihood a t z)) =
      gaugeLikelihood a t z :=
    fun z => ENNReal.toReal_ofReal (hpos z).le
  unfold gaugeRaw
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hmeas hlt]
    simpa [hnn, smul_eq_mul] using hf
  · rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt f]
    simp [hnn, smul_eq_mul]

end Parisi.Gauge.Proofs
