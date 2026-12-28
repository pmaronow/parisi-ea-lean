module
public import Parisi.AuxPath.Statements.IPMark

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open AuxPath.IP

private lemma ip_quotient_generic {A : Type} [MeasurableSpace A] [Nonempty A]
    (μ : Measure A) [IsProbabilityMeasure μ] (c : ℝ) (hc : 0 < c)
    (g T S : A → ℝ) (hg : Measurable g) (hgpos : ∀ a, 0 < g a)
    (hgi : Integrable g μ) (hI : 0 < ∫ a, g a ∂μ) (hTS : ∀ a, g a * T a = S a) :
    (∫ a, T a ∂normalizeMass (μ.withDensity (fun a => ENNReal.ofReal (c * g a)))) =
      (∫ a, S a ∂μ) / (∫ a, g a ∂μ) := by
  have hcg : Integrable (fun a => c * g a) μ := hgi.const_mul c
  have hnn : 0 ≤ᵐ[μ] (fun a => c * g a) :=
    Filter.Eventually.of_forall fun a => (mul_pos hc (hgpos a)).le
  have hmpos : 0 < c * ∫ a, g a ∂μ := mul_pos hc hI
  have hmass : (μ.withDensity (fun a => ENNReal.ofReal (c * g a))) Set.univ
      = ENNReal.ofReal (c * ∫ a, g a ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal hcg hnn).symm
  have hcond : 0 < (μ.withDensity (fun a => ENNReal.ofReal (c * g a))) Set.univ ∧
      (μ.withDensity (fun a => ENNReal.ofReal (c * g a))) Set.univ < ⊤ := by
    rw [hmass]
    exact ⟨ENNReal.ofReal_pos.mpr hmpos, ENNReal.ofReal_lt_top⟩
  have hnorm : normalizeMass (μ.withDensity (fun a => ENNReal.ofReal (c * g a))) =
      ((μ.withDensity (fun a => ENNReal.ofReal (c * g a))) Set.univ)⁻¹ •
        μ.withDensity (fun a => ENNReal.ofReal (c * g a)) := by
    unfold normalizeMass
    rw [ite_eq_left hcond]
  have hmeas : Measurable (fun a => ENNReal.ofReal (c * g a)) :=
    ENNReal.measurable_ofReal.comp (hg.const_mul c)
  have hpt : ∀ a, (ENNReal.ofReal (c * g a)).toReal • T a = c * S a := by
    intro a
    rw [ENNReal.toReal_ofReal (mul_pos hc (hgpos a)).le, smul_eq_mul, ← hTS a]
    ring
  have key : (∫ a, T a ∂(μ.withDensity (fun a => ENNReal.ofReal (c * g a)))) =
      c * ∫ a, S a ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun a => ENNReal.ofReal_lt_top) T]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hc' : c ≠ 0 := hc.ne'
  have hI' : ∫ a, g a ∂μ ≠ 0 := hI.ne'
  rw [hnorm, integral_smul_measure, ENNReal.toReal_inv, hmass,
    ENNReal.toReal_ofReal hmpos.le, smul_eq_mul, key]
  field_simp

public theorem auxPathIPQuotient : Parisi.auxPathIPQuotientStatement := by
  intro ht d L A _ _ μ _ z hz H s F hF hgi hI
  obtain ⟨hbm, hbpos, -, -, -, -⟩ := ht d L H s F hF
  have hg : Measurable (fun a => base H s (z a)) := hbm.comp hz
  have hT : ∀ a, base H s (z a) * terminalTest H s F (z a) = signedSum H s F (z a) := by
    intro a
    unfold terminalTest
    field_simp [(hbpos (z a)).ne']
  exact ip_quotient_generic μ (Real.exp (-continuation H s 0 0)) (Real.exp_pos _)
    (fun a => base H s (z a)) (fun a => terminalTest H s F (z a))
    (fun a => signedSum H s F (z a)) hg (fun a => hbpos (z a)) hgi hI hT

end Parisi.AuxPath.Proofs
