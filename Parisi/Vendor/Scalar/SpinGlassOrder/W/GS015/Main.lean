-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS015

open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

noncomputable section

section Helpers

variable {V : Type} [Fintype V]

theorem transition_self (p : Trial V) (b : Bond V → ℝ) (q : ℝ) (x : V → ℝ)
    (f : (V → ℝ) → ℝ) : p.transition b q q x f = f x := by
  simp [Trial.transition, Trial.segment, gridHistoryMean]

theorem cumulative_monotone (η : OrderParameter) : Monotone (cumulative η) := by
  intro a b hab
  unfold cumulative
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => le_trans hx hab)

theorem cumulative_nonneg (η : OrderParameter) (q : ℝ) : 0 ≤ cumulative η q :=
  ENNReal.toReal_nonneg

theorem cumulative_le_one (η : OrderParameter) (q : ℝ) : cumulative η q ≤ 1 := by
  unfold cumulative
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

def condGradAt (p : Trial V) (z : ℝ × Disorder V) : ℝ :=
  conditionalGradientEnergy p (fun e ↦ z.2 (.inl e)) 0
    ((projIcc (0 : ℝ) 1 zero_le_one z.1 : Icc (0 : ℝ) 1) : ℝ) (fieldValue z.2)

theorem projIcc_val_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ((projIcc (0 : ℝ) 1 zero_le_one r : Icc (0 : ℝ) 1) : ℝ) = r := by
  rw [projIcc_of_mem zero_le_one hr]

end Helpers

theorem main : SpinGlass.BP.GS.AverageConditionalVariation := by
  intro hK hcov hIHF V _ p hp η hη hmeas hbound hmass
  have hcard1 : 1 ≤ Fintype.card V := hp.1
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  have hGC := hcov hK V p hp
  have hμfin : IsFiniteMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw; infer_instance

  have hψ : Measurable (fun ω : Disorder V ↦ ((fun e ↦ ω (.inl e)), fieldValue ω)) :=
    (measurable_pi_iff.2 fun e ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun x ↦ measurable_pi_apply _)

  have hΦ : Measurable (condGradAt p) := by
    have hκ : Measurable (fun z : ℝ × Disorder V ↦
        ((projIcc (0 : ℝ) 1 zero_le_one z.1 : Icc (0 : ℝ) 1),
          ((fun e ↦ z.2 (.inl e)), fieldValue z.2))) :=
      (continuous_projIcc.measurable.comp measurable_fst).prodMk (hψ.comp measurable_snd)
    exact hmeas.comp hκ

  have hΦb : ∀ z : ℝ × Disorder V, 0 ≤ condGradAt p z ∧ condGradAt p z ≤ (Fintype.card V : ℝ) := by
    intro z
    have hmem := hbound _ (projIcc (0 : ℝ) 1 zero_le_one z.1 : Icc (0 : ℝ) 1).2
      (fun e ↦ z.2 (.inl e)) (fieldValue z.2)
    exact ⟨hmem.1, hmem.2⟩

  let gap : ℝ → ℝ := fun r ↦ cumulative η r - cumulative p.law r
  have hgap_meas : Measurable gap :=
    (cumulative_monotone η).measurable.sub (cumulative_monotone p.law).measurable
  have hgap_bd : ∀ r, |gap r| ≤ 1 := by
    intro r
    have h1 := cumulative_nonneg η r
    have h2 := cumulative_le_one η r
    have h3 := cumulative_nonneg p.law r
    have h4 := cumulative_le_one p.law r
    exact abs_le.2 ⟨by simp only [gap]; linarith, by simp only [gap]; linarith⟩

  have hint : Integrable (fun z : ℝ × Disorder V ↦ gap z.1 * condGradAt p z)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (gridDisorderLaw p.variances.1 p.variances.2.2)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    refine Integrable.of_bound ((hgap_meas.comp measurable_fst).mul hΦ).aestronglyMeasurable
      (Fintype.card V : ℝ) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hGa : |condGradAt p z| ≤ (Fintype.card V : ℝ) := by
      rw [abs_of_nonneg (hΦb z).1]; exact (hΦb z).2
    calc |gap z.1| * |condGradAt p z| ≤ 1 * (Fintype.card V : ℝ) :=
          mul_le_mul (hgap_bd _) hGa (abs_nonneg _) zero_le_one
      _ = (Fintype.card V : ℝ) := one_mul _

  have hLHS : p.expectAt 0 (fun b x ↦ massDirection p η b 0 x) =
      ∫ ω, massDirection p η (fun e ↦ ω (.inl e)) 0 (fieldValue ω)
        ∂(gridDisorderLaw p.variances.1 p.variances.2.2) := by
    rw [hIHF V p hp 0 ⟨le_rfl, zero_le_one⟩ (fun b x ↦ massDirection p η b 0 x)]
    simp only [transition_self]

  have hPhi : ∀ r ∈ Icc (0 : ℝ) 1,
      ∫ ω, condGradAt p (r, ω) ∂(gridDisorderLaw p.variances.1 p.variances.2.2) =
        (Fintype.card V : ℝ) * p.meanOverlap r := by
    intro r hr
    have hmo := (hGC.2.1 r hr).1
    have hIH : p.expectAt r (fun b x ↦ ∑ i, (p.magnetization b r x i) ^ 2) =
        ∫ ω, p.transition (fun e ↦ ω (.inl e)) 0 r (fieldValue ω)
          (fun y ↦ ∑ i, (p.magnetization (fun e ↦ ω (.inl e)) r y i) ^ 2)
          ∂(gridDisorderLaw p.variances.1 p.variances.2.2) :=
      hIHF V p hp r hr _
    have hpt : ∀ ω : Disorder V, condGradAt p (r, ω) =
        p.transition (fun e ↦ ω (.inl e)) 0 r (fieldValue ω)
          (fun y ↦ ∑ i, (p.magnetization (fun e ↦ ω (.inl e)) r y i) ^ 2) := by
      intro ω
      simp only [condGradAt, conditionalGradientEnergy, projIcc_val_of_mem hr]
    simp only [hpt]
    rw [hmo, ← hIH]
    field_simp

  have hmo_int : IntervalIntegrable p.meanOverlap volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hGC.2.2.2.1
  have hsrc_int : IntegrableOn (fun r ↦ gap r * p.meanOverlap r) (Ioc (0 : ℝ) 1) :=
    Integrable.bdd_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hmo_int)
      hgap_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs]; exact hgap_bd r)
  have hsrc : IntervalIntegrable (fun r ↦ gap r * p.meanOverlap r) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hsrc_int

  have hmass' : ∀ ω : Disorder V, massDirection p η (fun e ↦ ω (.inl e)) 0 (fieldValue ω) =
      (p.variances.2.1 / 2) * ∫ r in Ioc (0 : ℝ) 1, gap r * condGradAt p (r, ω) := by
    intro ω
    rw [hmass, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ ?_)
    simp only [gap, condGradAt, conditionalGradientEnergy, projIcc_val_of_mem (Ioc_subset_Icc_self hr)]

  have hswap : ∫ ω, (∫ r in Ioc (0 : ℝ) 1, gap r * condGradAt p (r, ω))
        ∂(gridDisorderLaw p.variances.1 p.variances.2.2) =
      ∫ r in Ioc (0 : ℝ) 1, ∫ ω, gap r * condGradAt p (r, ω)
        ∂(gridDisorderLaw p.variances.1 p.variances.2.2) :=
    (integral_integral_swap (f := fun r ω ↦ gap r * condGradAt p (r, ω)) hint).symm
  have hmain : ∫ ω, massDirection p η (fun e ↦ ω (.inl e)) 0 (fieldValue ω)
        ∂(gridDisorderLaw p.variances.1 p.variances.2.2) =
      (p.variances.2.1 / 2) * ∫ r in Ioc (0 : ℝ) 1,
        gap r * ((Fintype.card V : ℝ) * p.meanOverlap r) := by
    simp only [hmass']
    rw [integral_const_mul]
    congr 1
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ ?_)
    rw [integral_const_mul, hPhi r (Ioc_subset_Icc_self hr)]

  dsimp only
  refine ⟨hsrc, ?_⟩
  have hfun : (fun r ↦ gap r * ((Fintype.card V : ℝ) * p.meanOverlap r)) =
      fun r ↦ (Fintype.card V : ℝ) * (gap r * p.meanOverlap r) := by
    funext r; ring
  rw [hLHS, hmain, intervalIntegral.integral_of_le zero_le_one, hfun, integral_const_mul]
  field_simp
  rfl
end
end SpinGlass.W.GS015
