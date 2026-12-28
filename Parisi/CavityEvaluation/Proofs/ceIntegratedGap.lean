module
public import Parisi.CavityEvaluation.Statements.Limit

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory

private lemma ceGap_fiber (n : ℕ) (h : ℝ) (ν : ProbabilityMeasure ℝ)
    (hν : Integrable (Parisi.ceLog n h) (Parisi.ceProduct n ν)) :
    |Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν| ≤ Parisi.ceError n h ν := by
  have hc : Integrable (fun _ : Fin n → ℝ => Parisi.ceLimitLog h ν) (Parisi.ceProduct n ν) :=
    integrable_const _
  have hsub : ∫ x, (Parisi.ceLog n h x - Parisi.ceLimitLog h ν) ∂Parisi.ceProduct n ν
      = (∫ x, Parisi.ceLog n h x ∂Parisi.ceProduct n ν)
        - ∫ _ : Fin n → ℝ, Parisi.ceLimitLog h ν ∂Parisi.ceProduct n ν :=
    integral_sub hν hc
  have key : Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν
      = ∫ x, (Parisi.ceLog n h x - Parisi.ceLimitLog h ν) ∂Parisi.ceProduct n ν := by
    rw [hsub, integral_const]
    simp [Parisi.ceAverageLog]
  rw [key]
  exact abs_integral_le_integral_abs

public theorem ceIntegratedGap : Parisi.ceIntegratedGapStatement := by
  unfold Parisi.ceIntegratedGapStatement
  intro Q n h hfib hA hL hE
  have hpt : ∀ᵐ ν ∂Q.toMeasure,
      |Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν| ≤ Parisi.ceError n h ν := by
    filter_upwards [hfib] with ν hν using ceGap_fiber n h ν hν
  have habs : Integrable (fun ν => |Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν|)
      Q.toMeasure :=
    (hA.sub hL).abs
  calc |(∫ ν, Parisi.ceAverageLog n h ν ∂Q.toMeasure)
        - (∫ ν, Parisi.ceLimitLog h ν ∂Q.toMeasure)|
      = |∫ ν, (Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν) ∂Q.toMeasure| :=
        congrArg (fun x => |x|) (integral_sub hA hL).symm
    _ ≤ ∫ ν, |Parisi.ceAverageLog n h ν - Parisi.ceLimitLog h ν| ∂Q.toMeasure :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ν, Parisi.ceError n h ν ∂Q.toMeasure :=
        integral_mono_ae habs hE hpt

end Parisi.CavityEvaluation.Proofs
