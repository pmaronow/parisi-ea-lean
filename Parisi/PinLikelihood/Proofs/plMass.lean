module
public import Parisi.PinLikelihood.Statements.Change

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory
open scoped ENNReal

private lemma plMass_indicator_mem_Icc {Ω : Type} (S : Set Ω) (x : Ω) :
    0 ≤ S.indicator (fun _ => (1 : ℝ)) x ∧ S.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ S
  · simp [h]
  · simp [h]

private lemma plMass_pointwise {Ω : Type} (u : Ω → ℝ) (A : Ω → Ω) (S : Set Ω) (z : Ω) :
    ENNReal.ofReal (u z * S.indicator (fun _ => (1 : ℝ)) (A z)) =
      (A ⁻¹' S).indicator (fun a => ENNReal.ofReal (u a)) z := by
  by_cases h : A z ∈ S
  · rw [Set.indicator_of_mem h, mul_one,
      Set.indicator_of_mem (show z ∈ A ⁻¹' S from h)]
  · rw [Set.indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero,
      Set.indicator_of_notMem (show z ∉ A ⁻¹' S from h)]

public theorem plMass : Parisi.plMassStatement := by
  unfold Parisi.plMassStatement Parisi.plWeighted
  intro Ω _ μ u A hA hnn hint S hS
  have hind : Measurable (S.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hS
  have hAE : AEStronglyMeasurable (fun z => u z * S.indicator (fun _ => (1 : ℝ)) (A z)) μ :=
    hint.aestronglyMeasurable.mul (hind.comp hA).aestronglyMeasurable
  have hfint : Integrable (fun z => u z * S.indicator (fun _ => (1 : ℝ)) (A z)) μ := by
    refine Integrable.mono' hint.norm hAE (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    have hb : ‖S.indicator (fun _ => (1 : ℝ)) (A z)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(plMass_indicator_mem_Icc S (A z)).1],
        (plMass_indicator_mem_Icc S (A z)).2⟩
    calc ‖u z‖ * ‖S.indicator (fun _ => (1 : ℝ)) (A z)‖ ≤ ‖u z‖ * 1 :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖u z‖ := mul_one _
  have hfnn : (0 : Ω → ℝ) ≤ᵐ[μ] fun z => u z * S.indicator (fun _ => (1 : ℝ)) (A z) :=
    ae_of_all _ fun z => mul_nonneg (hnn z) (plMass_indicator_mem_Icc S (A z)).1
  rw [Measure.map_apply hA hS, withDensity_apply _ (hA hS),
    ofReal_integral_eq_lintegral_ofReal hfint hfnn]
  have key : (∫⁻ x, ENNReal.ofReal (u x * S.indicator (fun _ => (1 : ℝ)) (A x)) ∂μ) =
      ∫⁻ x, (A ⁻¹' S).indicator (fun a => ENNReal.ofReal (u a)) x ∂μ :=
    lintegral_congr fun z => plMass_pointwise u A S z
  rw [key, lintegral_indicator (hA hS)]

end Parisi.PinLikelihood.Proofs
