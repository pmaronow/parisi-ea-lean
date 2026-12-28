module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set Filter

private lemma unitTime_ae_mem_Ioc :
    ∀ᵐ s ∂(Parisi.ST.Ip.unitTime), s ∈ Ioc (0 : ℝ) 1 := by
  unfold Parisi.ST.Ip.unitTime
  exact ae_restrict_mem measurableSet_Ioc

private instance unitTime_isFiniteMeasure : IsFiniteMeasure Parisi.ST.Ip.unitTime := by
  unfold Parisi.ST.Ip.unitTime
  infer_instance

private lemma unitTime_real_univ : Parisi.ST.Ip.unitTime.real univ = 1 := by
  unfold Parisi.ST.Ip.unitTime
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

private lemma unitTime_integral_const (C : ℝ) :
    ∫ _ : ℝ, C ∂(Parisi.ST.Ip.unitTime) = C := by
  rw [integral_const, unitTime_real_univ, one_smul]

private lemma inner_integrable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (D : ℝ → Ω → ℝ) (C : ℝ)
    (hmeas : Measurable (Function.uncurry D))
    (hint : ∀ᵐ s ∂(Parisi.ST.Ip.unitTime),
      Integrable (D s) ν ∧ (∫ e, |D s e| ∂ν) ≤ C) :
    Integrable (fun s => ∫ e, |D s e| ∂ν) Parisi.ST.Ip.unitTime := by
  have hnorm : Measurable (fun p : ℝ × Ω => |Function.uncurry D p|) :=
    continuous_abs.measurable.comp hmeas
  have hsm : StronglyMeasurable (fun p : ℝ × Ω => |Function.uncurry D p|) :=
    hnorm.stronglyMeasurable
  have hF : StronglyMeasurable (fun s => ∫ e, |D s e| ∂ν) :=
    hsm.integral_prod_right'
  refine Integrable.mono' (integrable_const C) hF.aestronglyMeasurable ?_
  filter_upwards [hint] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun e => abs_nonneg _)]
  exact hs.2

public theorem StIpProduct : Parisi.StIpProductStatement := by
  unfold Parisi.StIpProductStatement
  intro Ω _ ν _ D C _ hmeas hbound
  have hint : ∀ᵐ s ∂(Parisi.ST.Ip.unitTime),
      Integrable (D s) ν ∧ (∫ e, |D s e| ∂ν) ≤ C := by
    filter_upwards [unitTime_ae_mem_Ioc] with s hs
    exact hbound s (Ioc_subset_Icc_self hs)
  have hFint : Integrable (fun s => ∫ e, |D s e| ∂ν) Parisi.ST.Ip.unitTime :=
    inner_integrable ν D C hmeas hint
  have hprod : Integrable (Function.uncurry D) (Parisi.ST.Ip.unitTime.prod ν) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hint] with s hs
      exact hs.1
    · exact hFint
  refine ⟨hprod, ?_⟩
  have hle : ∀ᵐ s ∂(Parisi.ST.Ip.unitTime), (∫ e, |D s e| ∂ν) ≤ C := by
    filter_upwards [hint] with s hs
    exact hs.2
  calc ∫ s, ∫ e, |D s e| ∂ν ∂(Parisi.ST.Ip.unitTime)
      ≤ ∫ _ : ℝ, C ∂(Parisi.ST.Ip.unitTime) :=
        integral_mono_ae hFint (integrable_const C) hle
    _ = C := unitTime_integral_const C

end Parisi.SingleTransfer.Proofs
