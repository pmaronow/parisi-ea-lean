-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.GaussianLSIBasics
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.HeatFlowRegularityPerturbed
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.HeatKernel

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open FormalizeSampling.HeatFlowDeBruijn FormalizeSampling.ProximalContraction
open scoped FormalizeSampling.OU

namespace FormalizeSampling.GaussianLSI

theorem heatKL_le_heatFisher_gaussianReal (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {v : ℝ}
    (hv : 0 < v) (hmom : Integrable (fun x => x ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    heatKL ρ (gaussianReal 0 v.toNNReal) t
      ≤ (v + t) / 2 * heatFisher ρ (gaussianReal 0 v.toNNReal) t := by
  have hreg := HeatFlowRegularity.heatFlowRegular_gaussianReal ρ hmom hv
  refine Gronwall.le_of_fisher_decay hv ht (fun s hs => hasDerivAt_heatKL hreg hs)
    (fun s hs => ?_) (heatFisher_nonneg ρ _ ht) fun T hT =>
      heatKL_le_div_two_mul ρ _ (integrable_sub_sq_prod hmom (integrable_sq_gaussianReal v))
        (ht.trans hT)
  have h := heatFisher_gaussianReal_le ρ hv ht (sub_pos.2 hs) (hreg.integrable_fisher t ht)
  rwa [add_sub_cancel, show v + t + (s - t) = v + s by ring] at h

theorem heatFlowLSI_gaussPotential_of_pos {α : ℝ} (hα : 0 < α) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hmom : Integrable (fun x => x ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    2 * α * heatKL ρ (Proximal.target (ProximalSharp.gaussPotential α)) t
      ≤ (1 + α * t) * heatFisher ρ (Proximal.target (ProximalSharp.gaussPotential α)) t := by
  rw [ProximalSharp.target_gaussPotential hα]
  have h := heatKL_le_heatFisher_gaussianReal ρ (inv_pos.2 hα) hmom ht
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * α)
  have e : 2 * α * ((α⁻¹ + t) / 2 * heatFisher ρ (gaussianReal 0 α⁻¹.toNNReal) t)
      = (1 + α * t) * heatFisher ρ (gaussianReal 0 α⁻¹.toNNReal) t := by
    field_simp
  linarith

theorem toReal_klDiv_heatKernel_comp_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {v : ℝ}
    (hv : 0 < v) (hmom : Integrable (fun x => x ^ 2) ρ) {t : ℝ} (ht : 0 < t) :
    (klDiv (FormalizeSampling.OU.heatKernel t.toNNReal ∘ₘ ρ)
        (gaussianReal 0 (v + t).toNNReal)).toReal
      ≤ (v + t) / 2 * ∫ y, gaussRelFlux ρ v t y ^ 2 / heatFlowDensity ρ t y := by
  have h := heatKL_le_heatFisher_gaussianReal ρ hv hmom ht
  have hb : FormalizeSampling.OU.heatKernel t.toNNReal ∘ₘ gaussianReal 0 v.toNNReal =
      gaussianReal 0 (v + t).toNNReal := by
    rw [Real.toNNReal_add hv.le ht.le, ← FormalizeSampling.OU.bind_heat]
    rfl
  rw [heatKL, hb, heatFisher] at h
  simp_rw [fisherIntegrand_gaussianReal ρ hv ht] at h
  exact h

theorem heatFisher_zero (ρ π : Measure ℝ) : heatFisher ρ π 0 = 0 := by
  have h0 : ∀ y, heatFlowDensity ρ 0 y = 0 := fun y => by simp [heatFlowDensity, heatDensity]
  simp [heatFisher, fisherIntegrand, h0]

end FormalizeSampling.GaussianLSI

namespace FormalizeSampling.HeatFlowRegularity

alias heatKL_le_heatFisher_gaussianReal_of_moment := GaussianLSI.heatKL_le_heatFisher_gaussianReal

end FormalizeSampling.HeatFlowRegularity
