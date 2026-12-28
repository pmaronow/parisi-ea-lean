module
public import Parisi.Brascamp.Statements.Transport

namespace Parisi.Brascamp.Proofs

open MeasureTheory Set
open scoped ENNReal

private lemma blRho_measurable {I : Type} [Fintype I] {U : (I → ℝ) → ℝ}
    (hU : Continuous U) :
    Measurable (fun x : I → ℝ => ENNReal.ofReal (Real.exp (-U x))) :=
  (Real.continuous_exp.measurable.comp hU.measurable.neg).ennreal_ofReal

private lemma blDensity_eq {I : Type} (U : (I → ℝ) → ℝ) {z : ℝ} (hz : 0 < z) :
    (fun x : I → ℝ => ENNReal.ofReal (Real.exp (-U x) / z)) =
      fun x : I → ℝ => (ENNReal.ofReal z)⁻¹ * ENNReal.ofReal (Real.exp (-U x)) := by
  funext x
  rw [div_eq_mul_inv, mul_comm (Real.exp (-U x)) z⁻¹, ENNReal.ofReal_mul (inv_nonneg.2 hz.le),
    ENNReal.ofReal_inv_of_pos hz]

private lemma blMass {I : Type} [Fintype I] (P : Parisi.Law (I → ℝ)) (U : (I → ℝ) → ℝ)
    (hU : Continuous U) (z : ℝ) (hz : 0 < z)
    (hP : P.toMeasure =
      (volume.restrict univ).withDensity fun x => ENNReal.ofReal (Real.exp (-U x) / z)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-U x))) = ENNReal.ofReal z := by
  have hmeas := blRho_measurable hU
  rw [Measure.restrict_univ] at hP
  have h1 : P.toMeasure univ = (ENNReal.ofReal z)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, blDensity_eq U hz]
    exact lintegral_const_mul _ hmeas
  have hPu : P.toMeasure univ = 1 := measure_univ
  have ha0 : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.2 hz).ne'
  have haT : ENNReal.ofReal z ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (∫⁻ x, ENNReal.ofReal (Real.exp (-U x)))
      = ENNReal.ofReal z * ((ENNReal.ofReal z)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (-U x))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 haT, one_mul]
    _ = ENNReal.ofReal z := by rw [← h1, hPu, mul_one]

public theorem blNormalize : Parisi.blNormalizeStatement := by
  intro I _ P U hU hd
  obtain ⟨z, hz, hP⟩ := hd
  have hI := blMass P U hU z hz hP
  refine ⟨ENNReal.ofReal z, ENNReal.ofReal_pos.2 hz, ENNReal.ofReal_lt_top, hI, ?_⟩
  have ha0 : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.2 hz).ne'
  rw [Measure.restrict_univ] at hP
  rw [hP, blDensity_eq U hz]
  exact withDensity_smul' _ _ (ENNReal.inv_ne_top.2 ha0)

end Parisi.Brascamp.Proofs
