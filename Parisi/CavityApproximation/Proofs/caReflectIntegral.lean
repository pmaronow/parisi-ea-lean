module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory
open Cascade Contracts

private lemma caF_measurable_aux {n : ℕ} (h : ℝ) : Measurable (Parisi.caF (n := n) h) := by
  unfold Parisi.caF
  have hs : Measurable (fun y : CaVec n => (∑ i, 2 * Real.cosh (h + y i)) / n) := by
    fun_prop
  exact Real.measurable_log.comp hs

private lemma caF_neg_integrable_aux {n : ℕ} (μ : Measure (CaVec n)) (h : ℝ)
    (hinv : μ.map (fun y => -y) = μ) (hint : Integrable (Parisi.caF h) μ) :
    Integrable (fun y => Parisi.caF h (-y)) μ := by
  have hneg : Measurable (fun y : CaVec n => -y) := measurable_neg
  have h1 : Integrable (Parisi.caF h) (μ.map (fun y : CaVec n => -y)) := by
    rw [hinv]
    exact hint
  exact (integrable_map_measure (caF_measurable_aux h).aestronglyMeasurable
    hneg.aemeasurable).mp h1

private lemma caF_neg_integral_aux {n : ℕ} (μ : Measure (CaVec n)) (h : ℝ)
    (hinv : μ.map (fun y => -y) = μ) :
    ∫ y, Parisi.caF h (-y) ∂μ = ∫ y, Parisi.caF h y ∂μ := by
  have hneg : Measurable (fun y : CaVec n => -y) := measurable_neg
  have h2 := integral_map (μ := μ) (φ := fun y : CaVec n => -y) hneg.aemeasurable
    (caF_measurable_aux (n := n) h).aestronglyMeasurable
  rw [hinv] at h2
  exact h2.symm

public theorem caReflectIntegral : Parisi.caReflectIntegralStatement := by
  unfold Parisi.caReflectIntegralStatement
  intro n μ hμ h hinv hint hpt
  have hneg_int : Integrable (fun y => Parisi.caF h (-y)) μ :=
    caF_neg_integrable_aux μ h hinv hint
  have hneg_eq : ∫ y, Parisi.caF h (-y) ∂μ = ∫ y, Parisi.caF h y ∂μ :=
    caF_neg_integral_aux μ h hinv
  have hsum : ∫ y, (Parisi.caF h y + Parisi.caF h (-y)) ∂μ
      = 2 * ∫ y, Parisi.caF h y ∂μ := by
    rw [integral_add hint hneg_int, hneg_eq]
    ring
  have hconst : ∫ _y : CaVec n, 2 * terminal h ∂μ = 2 * terminal h := by
    simp
  have hlow : ∫ _y : CaVec n, 2 * terminal h ∂μ
      ≤ ∫ y, (Parisi.caF h y + Parisi.caF h (-y)) ∂μ :=
    integral_mono (integrable_const _) (hint.add hneg_int) (fun y => (hpt y).1)
  rw [hconst, hsum] at hlow
  refine ⟨?_, ?_⟩
  · linarith
  · have hcongr : ∀ y : CaVec n, Parisi.caF (-h) y = Parisi.caF h (-y) :=
      fun y => (hpt y).2
    simp only [hcongr]
    exact hneg_eq

end Parisi.CavityApproximation.Proofs
