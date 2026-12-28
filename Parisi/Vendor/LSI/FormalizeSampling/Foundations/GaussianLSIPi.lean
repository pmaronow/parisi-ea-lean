-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.GaussianLSIBasicsPi
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.HeatFlowRegularityPerturbedPi

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped NNReal ENNReal

namespace FormalizeSampling.GaussianLSIPi

open FormalizeSampling.HeatKernelPi FormalizeSampling.HeatFlowDeBruijnPi

variable {d : ℕ}

theorem heatKL_le_heatFisher_gaussian (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    {v : ℝ} (hv : 0 < v) (hmom : Integrable (fun x => ∑ i, x i ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    heatKL ρ (Measure.pi fun _ : Fin d => gaussianReal 0 v.toNNReal) t
      ≤ (v + t) / 2 * heatFisher ρ (Measure.pi fun _ : Fin d => gaussianReal 0 v.toNNReal) t := by
  have hreg := HeatFlowRegularityPi.heatFlowRegularPi_gaussian ρ hmom hv
  refine Gronwall.le_of_fisher_decay hv ht (fun s hs => hasDerivAt_heatKL hreg hs)
    (fun s hs => ?_) (heatFisher_nonneg ρ _ ht) fun T hT =>
      heatKL_le_div_two_mul ρ _
        (integrable_sum_sub_sq_prod hmom (integrable_sum_sq_pi_gaussianReal v)) (ht.trans hT)
  have h := heatFisher_gaussian_le ρ hv ht (sub_pos.2 hs) (hreg.integrable_fisher t ht)
  rwa [add_sub_cancel, show v + t + (s - t) = v + s by ring] at h

theorem toReal_klDiv_heatKernelPi_comp_le (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    {v : ℝ} (hv : 0 < v) (hmom : Integrable (fun x => ∑ i, x i ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    (klDiv (heatKernelPi t.toNNReal ∘ₘ ρ)
        (Measure.pi fun _ : Fin d => gaussianReal 0 (v + t).toNNReal)).toReal
      ≤ (v + t) / 2 *
        ∫ y, (∑ i, gaussRelFluxPi ρ v t y i ^ 2) / heatFlowDensityPi ρ t y := by
  have h := heatKL_le_heatFisher_gaussian ρ hv hmom ht
  rw [heatKL, heatKernelPi_comp_pi_gaussianReal hv.le ht.le, heatFisher] at h
  simp_rw [fisherIntegrand_gaussian ρ hv ht] at h
  exact h

theorem heatFlowLSI_gaussian_of_pos {α : ℝ} (hα : 0 < α) (ρ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ρ] (hmom : Integrable (fun x => ∑ i, x i ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    2 * α * heatKL ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal) t
      ≤ (1 + α * t) *
        heatFisher ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal) t := by
  have h := heatKL_le_heatFisher_gaussian ρ (inv_pos.2 hα) hmom ht
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * α)
  have e : 2 * α * ((α⁻¹ + t) / 2 *
      heatFisher ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal) t)
      = (1 + α * t) *
        heatFisher ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal) t := by
    field_simp
  linarith

theorem toReal_klDiv_heatKernelPi_le_gaussian {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    (hKL : klDiv ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal) ≠ ⊤)
    (hmom : Integrable (fun x => ∑ i, x i ^ 2) ρ) :
    (klDiv (heatKernelPi η.toNNReal ∘ₘ ρ)
        (heatKernelPi η.toNNReal ∘ₘ Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal)).toReal
      ≤ (klDiv ρ (Measure.pi fun _ : Fin d => gaussianReal 0 α⁻¹.toNNReal)).toReal /
        (1 + α * η) :=
  toReal_klDiv_heatKernelPi_le_of_regular hα.le hη hKL
    (HeatFlowRegularityPi.heatFlowRegularPi_gaussian ρ hmom (inv_pos.2 hα)) (fun _ ht => ht.1)
    fun _ ht => heatFlowLSI_gaussian_of_pos hα ρ hmom ht.1

end FormalizeSampling.GaussianLSIPi

namespace FormalizeSampling.HeatFlowRegularityPi

alias heatKL_le_heatFisher_gaussian_of_moment := GaussianLSIPi.heatKL_le_heatFisher_gaussian

end FormalizeSampling.HeatFlowRegularityPi
