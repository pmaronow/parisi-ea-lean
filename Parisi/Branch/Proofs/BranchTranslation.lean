module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory
open Parisi.Branch

public theorem BranchTranslation : Parisi.BranchTranslationStatement := by
  unfold Parisi.BranchTranslationStatement
  intro p a hrn hdens f B hf hB
  unfold Parisi.Branch.cm
  constructor
  · have hprodMeas : Measurable (fun h => (rn p a h : ℂ) * f h) := by
      fun_prop [rn]
    have hdomInt : Integrable (fun h => B * rn p a h) (gauss p) := hrn.const_mul B
    have hprod : Integrable (fun h => (rn p a h : ℂ) * f h) (gauss p) :=
      Integrable.mono' hdomInt hprodMeas.aestronglyMeasurable
        (ae_of_all _ fun h => by
          have hrn_nonneg : 0 ≤ rn p a h := by
            change 0 ≤ Real.exp ((a * h - a ^ 2 / 2) / p.γ)
            exact Real.exp_nonneg _
          calc
            ‖(rn p a h : ℂ) * f h‖ = rn p a h * ‖f h‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hrn_nonneg]
            _ ≤ rn p a h * B := mul_le_mul_of_nonneg_left (hB h) hrn_nonneg
            _ = B * rn p a h := by ring)
    exact hprod
  · have hv : p.γ.toNNReal ≠ 0 :=
      ne_of_gt (Real.toNNReal_pos.mpr p.hγ)
    have hmap : (gauss p).map (fun h : ℝ => h + a) =
        gaussianReal a p.γ.toNNReal := by
      change (gaussianReal 0 p.γ.toNNReal).map (fun h : ℝ => h + a) = _
      simpa using (gaussianReal_map_add_const (μ := 0) (v := p.γ.toNNReal) a)
    have hshift : (∫ h, f (h + a) ∂gauss p) =
        ∫ h, f h ∂gaussianReal a p.γ.toNNReal := by
      calc
        (∫ h, f (h + a) ∂gauss p) =
            ∫ x, f x ∂((gauss p).map (fun h : ℝ => h + a)) := by
              symm
              exact integral_map (measurable_id.add_const a).aemeasurable
                hf.aestronglyMeasurable
        _ = ∫ h, f h ∂gaussianReal a p.γ.toNNReal := by rw [hmap]
    have hweighted : (∫ h, (rn p a h : ℂ) * f h ∂gauss p) =
        ∫ h, (gaussianPDFReal a p.γ.toNNReal h : ℂ) * f h := by
      change (∫ h, (rn p a h : ℂ) * f h ∂gaussianReal 0 p.γ.toNNReal) = _
      rw [integral_gaussianReal_eq_integral_smul hv]
      apply integral_congr_ae
      filter_upwards [] with h
      calc
        (gaussianPDFReal 0 p.γ.toNNReal h : ℂ) *
            ((rn p a h : ℂ) * f h) =
            ((gaussianPDFReal 0 p.γ.toNNReal h : ℂ) * (rn p a h : ℂ)) * f h := by ring
        _ = ((gaussianPDFReal 0 p.γ.toNNReal h * rn p a h : ℝ) : ℂ) * f h := by
          rw [← Complex.ofReal_mul]
        _ = (gaussianPDFReal a p.γ.toNNReal h : ℂ) * f h := by rw [hdens h]
    have htarget : (∫ h, f h ∂gaussianReal a p.γ.toNNReal) =
        ∫ h, (gaussianPDFReal a p.γ.toNNReal h : ℂ) * f h := by
      rw [integral_gaussianReal_eq_integral_smul hv]
      simp_rw [Complex.real_smul]
    exact hweighted.trans (htarget.symm.trans hshift.symm)

end Parisi.Branch.Proofs
