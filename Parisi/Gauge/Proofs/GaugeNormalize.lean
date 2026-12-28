module
public import Parisi.Gauge.Statements.Measures

namespace Parisi.Gauge.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Local

section Aux

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma gauge_likelihood_pos {a : Noise V} (ha : gaugeRegular a)
    (t : Option (Spin V)) (z : Noise V) : 0 < gaugeLikelihood a t z := by
  unfold gaugeRegular at ha
  obtain ⟨_, _, hpos, _⟩ := ha
  cases t with
  | none => exact (hpos z (allPlus V)).1
  | some τ => exact mul_pos (hpos z (allPlus V)).1 (hpos z τ).1

private lemma gauge_mass_pos {a : Noise V} (ha : gaugeRegular a)
    (t : Option (Spin V))
    (hint : Integrable (gaugeLikelihood a t) (iid (Features V)).toMeasure) :
    0 < gaugeMass a t := by
  have hnn : (0 : Noise V → ℝ) ≤ gaugeLikelihood a t :=
    fun z => (gauge_likelihood_pos ha t z).le
  unfold gaugeMass
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (gaugeLikelihood a t) = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, Function.mem_support]
    exact (gauge_likelihood_pos ha t z).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma gauge_raw_univ {a : Noise V} (ha : gaugeRegular a)
    (t : Option (Spin V))
    (hint : Integrable (gaugeLikelihood a t) (iid (Features V)).toMeasure) :
    gaugeRaw a t Set.univ = ENNReal.ofReal (gaugeMass a t) := by
  have hnn : (0 : Noise V → ℝ) ≤ gaugeLikelihood a t :=
    fun z => (gauge_likelihood_pos ha t z).le
  have hae : 0 ≤ᵐ[(iid (Features V)).toMeasure] gaugeLikelihood a t :=
    Filter.Eventually.of_forall fun z => (gauge_likelihood_pos ha t z).le
  unfold gaugeRaw gaugeMass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hint hae]

private lemma gauge_mass_ofReal_ne_zero {a : Noise V} (ha : gaugeRegular a)
    (t : Option (Spin V))
    (hint : Integrable (gaugeLikelihood a t) (iid (Features V)).toMeasure) :
    ENNReal.ofReal (gaugeMass a t) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (gauge_mass_pos ha t hint)).ne'

private lemma gauge_normalized_measure_isProb {a : Noise V} (ha : gaugeRegular a)
    (t : Option (Spin V))
    (hint : Integrable (gaugeLikelihood a t) (iid (Features V)).toMeasure) :
    IsProbabilityMeasure ((ENNReal.ofReal (gaugeMass a t))⁻¹ • gaugeRaw a t) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, gauge_raw_univ ha t hint]
  exact ENNReal.inv_mul_cancel (gauge_mass_ofReal_ne_zero ha t hint) ENNReal.ofReal_ne_top

end Aux

public theorem GaugeNormalize : Parisi.GaugeNormalizeStatement := by
  unfold Parisi.GaugeNormalizeStatement
  intro V _ _ a ha t hint
  refine ⟨gauge_mass_pos ha t hint, ?_⟩
  have _hprob := gauge_normalized_measure_isProb ha t hint
  refine ⟨Measure.toProbabilityMeasure ((ENNReal.ofReal (gaugeMass a t))⁻¹ • gaugeRaw a t), ?_⟩
  show gaugeRaw a t = ENNReal.ofReal (gaugeMass a t) •
    ((ENNReal.ofReal (gaugeMass a t))⁻¹ • gaugeRaw a t)
  rw [smul_smul, ENNReal.mul_inv_cancel (gauge_mass_ofReal_ne_zero ha t hint)
    ENNReal.ofReal_ne_top, one_smul]

end Parisi.Gauge.Proofs
