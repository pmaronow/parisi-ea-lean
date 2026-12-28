module
public import Parisi.ShiftedFields.Statements.Variation

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory
open scoped ENNReal

private theorem sfAbsGap_integrable (Y : Type) [MeasurableSpace Y] (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    Integrable (fun x => |sfGap Q P x|) (Q + P) := by
  have hQ : Integrable (fun x => (Q.rnDeriv (Q + P) x).toReal) (Q + P) :=
    Measure.integrable_toReal_rnDeriv
  have hP : Integrable (fun x => (P.rnDeriv (Q + P) x).toReal) (Q + P) :=
    Measure.integrable_toReal_rnDeriv
  exact (hQ.sub hP).abs

private theorem sfAbsGap_integral_eq (Y : Type) [MeasurableSpace Y] (Q P : Measure Y)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    (∫ x, |sfGap Q P x| ∂(Q + P)) = 2 * (sfHalfGap Q P).toReal := by
  have hI : Integrable (fun x => |sfGap Q P x|) (Q + P) := sfAbsGap_integrable Y Q P
  have hnn : 0 ≤ᵐ[Q + P] (fun x => |sfGap Q P x|) :=
    Filter.Eventually.of_forall fun x => abs_nonneg _
  have hkey : ENNReal.ofReal (∫ x, |sfGap Q P x| ∂(Q + P))
      = ∫⁻ x, ENNReal.ofReal |sfGap Q P x| ∂(Q + P) :=
    ofReal_integral_eq_lintegral_ofReal hI hnn
  have hI0 : 0 ≤ ∫ x, |sfGap Q P x| ∂(Q + P) :=
    integral_nonneg fun x => abs_nonneg _
  unfold sfHalfGap
  rw [← hkey, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hI0]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  ring

public theorem sfGapMass : Parisi.sfGapMassStatement := by
  intro Y instY Q P instQ instP
  exact ⟨sfAbsGap_integrable Y Q P, sfAbsGap_integral_eq Y Q P⟩

end Parisi.ShiftedFields.Proofs
