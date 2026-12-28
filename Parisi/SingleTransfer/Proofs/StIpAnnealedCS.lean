module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma sqrt_memLp_two_aux {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {U : Ω → ℝ}
    (h0 : ∀ x, 0 ≤ U x) (hU : Integrable U ν) :
    AEStronglyMeasurable (fun x => Real.sqrt (U x)) ν ∧
      MemLp (fun x => Real.sqrt (U x)) 2 ν := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (U x)) ν :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hU.aestronglyMeasurable
  refine ⟨hm, (memLp_two_iff_integrable_sq hm).2 ?_⟩
  refine hU.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.sq_sqrt (h0 x)]

private lemma sqrt_mul_sqrt_le_aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt u * Real.sqrt v ≤ (u + v) / 2 := by
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, sq_nonneg (Real.sqrt u - Real.sqrt v)]

private lemma integral_sqrt_rpow_two_aux {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → ℝ} (h0 : ∀ x, 0 ≤ U x) :
    (∫ x, Real.sqrt (U x) ^ (2 : ℝ) ∂ν) = ∫ x, U x ∂ν := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show Real.sqrt (U x) ^ (2 : ℝ) = U x
  rw [Real.rpow_two, Real.sq_sqrt (h0 x)]

private lemma annealedCS_aux {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (D U V : Ω → ℝ)
    (A B : ℝ) (hD : Measurable D) (hU0 : ∀ x, 0 ≤ U x) (hV0 : ∀ x, 0 ≤ V x)
    (hU : Integrable U ν) (hUA : (∫ x, U x ∂ν) ≤ A) (hV : Integrable V ν)
    (hVB : (∫ x, V x ∂ν) ≤ B)
    (hDb : ∀ᵐ x ∂ν, |D x| ≤ Real.sqrt (U x) * Real.sqrt (V x)) :
    Integrable D ν ∧ (∫ x, |D x| ∂ν) ≤ Real.sqrt A * Real.sqrt B := by
  obtain ⟨hfm, hf⟩ := sqrt_memLp_two_aux hU0 hU
  obtain ⟨hgm, hg⟩ := sqrt_memLp_two_aux hV0 hV

  have hprod_m : AEStronglyMeasurable (fun x => Real.sqrt (U x) * Real.sqrt (V x)) ν :=
    hfm.mul hgm
  have hprod_i : Integrable (fun x => Real.sqrt (U x) * Real.sqrt (V x)) ν := by
    refine Integrable.mono' ((hU.add hV).div_const 2) hprod_m
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact sqrt_mul_sqrt_le_aux (U x) (V x) (hU0 x) (hV0 x)

  have hDint : Integrable D ν := by
    refine Integrable.mono' hprod_i hD.aestronglyMeasurable ?_
    filter_upwards [hDb] with x hx
    rw [Real.norm_eq_abs]
    exact hx
  refine ⟨hDint, ?_⟩

  have hf0 : 0 ≤ᵐ[ν] (fun x => Real.sqrt (U x)) :=
    Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _
  have hg0 : 0 ≤ᵐ[ν] (fun x => Real.sqrt (V x)) :=
    Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _
  have hf2 : MemLp (fun x => Real.sqrt (U x)) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]; exact hf
  have hg2 : MemLp (fun x => Real.sqrt (V x)) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]; exact hg
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf0 hg0 hf2 hg2
  rw [integral_sqrt_rpow_two_aux hU0, integral_sqrt_rpow_two_aux hV0] at hholder
  have hUnn : 0 ≤ ∫ x, U x ∂ν := integral_nonneg (fun x => hU0 x)
  have hVnn : 0 ≤ ∫ x, V x ∂ν := integral_nonneg (fun x => hV0 x)
  have hA0 : 0 ≤ A := le_trans hUnn hUA
  have hpowU : (∫ x, U x ∂ν) ^ (1 / (2 : ℝ)) ≤ A ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow hUnn hUA (by norm_num)
  have hpowV : (∫ x, V x ∂ν) ^ (1 / (2 : ℝ)) ≤ B ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow hVnn hVB (by norm_num)
  have hprod_bound : (∫ x, Real.sqrt (U x) * Real.sqrt (V x) ∂ν) ≤
      Real.sqrt A * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow A, Real.sqrt_eq_rpow B]
    exact le_trans hholder
      (mul_le_mul hpowU hpowV (Real.rpow_nonneg hVnn _) (Real.rpow_nonneg hA0 _))

  have habs_le : (∫ x, |D x| ∂ν) ≤ ∫ x, Real.sqrt (U x) * Real.sqrt (V x) ∂ν :=
    integral_mono_ae hDint.abs hprod_i hDb
  exact le_trans habs_le hprod_bound

public theorem StIpAnnealedCS : Parisi.StIpAnnealedCSStatement := by
  intro Ω _ ν D U V A B hD hU0 hV0 hU hUA hV hVB hDb
  exact annealedCS_aux ν D U V A B hD hU0 hV0 hU hUA hV hVB hDb

end Parisi.SingleTransfer.Proofs
