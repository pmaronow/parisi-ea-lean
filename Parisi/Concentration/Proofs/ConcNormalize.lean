module
public import Parisi.Concentration.Statements.Density

namespace Parisi.Concentration.Proofs

open MeasureTheory Set
open Parisi

private lemma lintegral_exp_eq_of_mass {n : ℕ} (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ)
    (Z : ℝ) (hZ : 0 < Z)
    (hQ : Q.toMeasure =
      (volume.restrict univ).withDensity fun x => ENNReal.ofReal (Real.exp (-V x) / Z)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) = ENNReal.ofReal Z := by
  have h1 : (volume.restrict univ).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-V x) / Z)) univ = 1 := by
    rw [← hQ]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ] at h1
  simp only [Measure.restrict_univ] at h1
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-V x))
      = ∫⁻ x, ENNReal.ofReal Z * ENNReal.ofReal (Real.exp (-V x) / Z) := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul hZ.le]
        congr 1
        field_simp [hZ.ne']
    _ = ENNReal.ofReal Z * ∫⁻ x, ENNReal.ofReal (Real.exp (-V x) / Z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal Z := by rw [h1, mul_one]

public theorem ConcNormalize : Parisi.ConcNormalizeStatement := by
  unfold Parisi.ConcNormalizeStatement
  intro n Q V hVc hconv hdens
  obtain ⟨Z, hZ, hQ⟩ := hdens
  have hlin := lintegral_exp_eq_of_mass Q V Z hZ hQ
  have hmeas : AEStronglyMeasurable (fun z => Real.exp (-V z)) volume :=
    (hVc.neg.rexp).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[volume] (fun z => Real.exp (-V z)) :=
    ae_of_all volume fun z => (Real.exp_pos _).le
  have hfin : ∫⁻ a, ENNReal.ofReal (Real.exp (-V a)) ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hint : Integrable (fun z => Real.exp (-V z)) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1 hfin
  have hI : ∫ z, Real.exp (-V z) = Z := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, hlin, ENNReal.toReal_ofReal hZ.le]
  unfold Parisi.concPrepared
  refine ⟨hconv, hint, by rw [hI]; exact hZ, ?_⟩
  rw [hI, hQ, Measure.restrict_univ]

end Parisi.Concentration.Proofs
