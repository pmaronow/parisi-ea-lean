-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.HeatFlowDeBruijn
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.GaussianKL
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.MeasureHelpers

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped NNReal ENNReal

namespace FormalizeSampling.HeatKernelPi

open FormalizeSampling.MeasureHelpers (pi_dirac lintegral_pi_prod pi_withDensity_ofReal)

open FormalizeSampling.HeatFlowDeBruijn (heatDensity heatDensity_pos heatDensity_le
  continuous_heatDensity gaussianPDFReal_eq_heatDensity)

variable {d : ℕ}

noncomputable def heatKernelPi (t : ℝ≥0) : Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun x := Measure.pi fun i => gaussianReal (x i) t
  measurable' := by
    have e : (fun x : Fin d → ℝ => Measure.pi fun i => gaussianReal (x i) t) =
        fun x => (Measure.pi fun _ : Fin d => gaussianReal 0 t).map (fun y i => y i + x i) :=
      funext fun x => GaussianIncrement.pi_gaussianReal_eq_map x t
    rw [e]
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hg : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun i => p.2 i + p.1 i := by
      fun_prop
    have := measurable_measure_prodMk_left
      (ν := Measure.pi fun _ : Fin d => gaussianReal 0 t) (hg hs)
    convert this using 1
    funext x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl

theorem heatKernelPi_apply (t : ℝ≥0) (x : Fin d → ℝ) :
    heatKernelPi t x = Measure.pi fun i => gaussianReal (x i) t := rfl

instance isMarkovKernel_heatKernelPi (t : ℝ≥0) : IsMarkovKernel (heatKernelPi (d := d) t) :=
  ⟨fun x => by rw [heatKernelPi_apply]; infer_instance⟩

theorem measurable_heatKernelPi (t : ℝ≥0) : Measurable (heatKernelPi (d := d) t) :=
  (heatKernelPi t).measurable

theorem heatKernelPi_zero : heatKernelPi (d := d) 0 = Kernel.id := by
  ext1 x
  rw [heatKernelPi_apply, Kernel.id_apply]
  simp_rw [gaussianReal_zero_var]
  exact pi_dirac x

theorem bind_heatKernelPi (s t : ℝ≥0) (x : Fin d → ℝ) :
    (heatKernelPi t x).bind (heatKernelPi s) = heatKernelPi (s + t) x := by
  rw [heatKernelPi_apply (s + t)]
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hS)
    (measurable_heatKernelPi s).aemeasurable]
  simp_rw [heatKernelPi_apply s, Measure.pi_pi]
  rw [heatKernelPi_apply t, lintegral_pi_prod _ (fun i u => gaussianReal u s (S i))
    (fun i => (OU.heatKernel s).measurable_coe (hS i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := OU.bind_heat t s (x i)
  rw [add_comm t s] at h
  rw [← h, Measure.bind_apply (f := fun y => gaussianReal y s) (hS i)
    (OU.heatKernel s).measurable.aemeasurable]

theorem heatKernelPi_comp_heatKernelPi (s t : ℝ≥0) :
    heatKernelPi s ∘ₖ heatKernelPi t = heatKernelPi (d := d) (s + t) := by
  ext1 x
  rw [Kernel.comp_apply, bind_heatKernelPi]

noncomputable def heatDensityPi (t : ℝ) (z : Fin d → ℝ) : ℝ := ∏ i, heatDensity t (z i)

theorem heatDensityPi_eq_exp (t : ℝ) (z : Fin d → ℝ) :
    heatDensityPi t z =
      (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d * Real.exp (-(∑ i, z i ^ 2) / (2 * t)) := by
  unfold heatDensityPi heatDensity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [neg_div]

theorem heatDensityPi_pos {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) : 0 < heatDensityPi t z :=
  Finset.prod_pos fun _ _ => heatDensity_pos ht _

theorem heatDensityPi_le {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) :
    heatDensityPi t z ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ ^ d := by
  unfold heatDensityPi
  calc ∏ i, heatDensity t (z i) ≤ ∏ _i : Fin d, (Real.sqrt (2 * Real.pi * t))⁻¹ := ?_
    _ = _ := by simp
  gcongr with i
  · exact fun i _ => (heatDensity_pos ht _).le
  · exact heatDensity_le ht _

theorem continuous_heatDensityPi (t : ℝ) : Continuous (heatDensityPi (d := d) t) := by
  unfold heatDensityPi
  exact continuous_finsetProd _ fun i _ => (continuous_heatDensity t).comp (continuous_apply i)

theorem heatKernelPi_eq_withDensity {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    heatKernelPi t.toNNReal x =
      volume.withDensity fun y => ENNReal.ofReal (heatDensityPi t (y - x)) := by
  have ht' : t.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact ht
  rw [heatKernelPi_apply]
  simp_rw [gaussianReal_of_var_ne_zero _ ht', gaussianPDF_def]
  rw [pi_withDensity_ofReal (fun i => integrable_gaussianPDFReal _ _)
    (fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [gaussianPDFReal_eq_heatDensity ht]
  rfl

noncomputable def heatKL (ρ π : Measure (Fin d → ℝ)) (t : ℝ) : ℝ :=
  (klDiv (heatKernelPi t.toNNReal ∘ₘ ρ) (heatKernelPi t.toNNReal ∘ₘ π)).toReal

theorem heatKL_zero (ρ π : Measure (Fin d → ℝ)) : heatKL ρ π 0 = (klDiv ρ π).toReal := by
  simp [heatKL, heatKernelPi_zero, Measure.id_comp]

theorem heatKL_le_klDiv (ρ π : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] (hKL : klDiv ρ π ≠ ⊤) (t : ℝ) :
    heatKL ρ π t ≤ (klDiv ρ π).toReal :=
  ENNReal.toReal_mono hKL (klDiv_comp_right_le _ _ _)

theorem heatKL_le_heatKL_zero (ρ π : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] (hKL : klDiv ρ π ≠ ⊤) (t : ℝ) : heatKL ρ π t ≤ heatKL ρ π 0 := by
  rw [heatKL_zero]; exact heatKL_le_klDiv ρ π hKL t

theorem heatKL_heatKernelPi_comp (ρ₀ π₀ : Measure (Fin d → ℝ)) {σ t : ℝ} (hσ : 0 ≤ σ)
    (ht : 0 ≤ t) :
    heatKL (heatKernelPi σ.toNNReal ∘ₘ ρ₀) (heatKernelPi σ.toNNReal ∘ₘ π₀) t =
      heatKL ρ₀ π₀ (σ + t) := by
  simp only [heatKL]
  rw [Measure.comp_assoc, Measure.comp_assoc, heatKernelPi_comp_heatKernelPi,
    Real.toNNReal_add hσ ht, add_comm]

end FormalizeSampling.HeatKernelPi
