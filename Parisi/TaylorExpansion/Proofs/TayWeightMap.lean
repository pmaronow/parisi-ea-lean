module
public import Parisi.TaylorExpansion.Statements.Expectation

open MeasureTheory Parisi.Cascade
open scoped ENNReal

namespace Parisi.TaylorExpansion.Proofs

variable {r : ℕ}

private lemma tayIndicator_measurable {m : Fin r → ℝ} {S : Set (Branches r)} {α : Branches r}
    (hleaf : ∀ β, Measurable fun ω => leafMass m ω β) (htot : Measurable (totalMass m)) :
    Measurable fun ω => S.indicator (fun β => leafMass m ω β * (totalMass m ω)⁻¹) α := by
  by_cases hα : α ∈ S
  · simp only [Set.indicator_of_mem hα]
    exact (hleaf α).mul htot.inv
  · simp only [Set.indicator_of_notMem hα]
    exact measurable_const

private lemma tayTsum_measurable {m : Fin r → ℝ} (S : Set (Branches r))
    (hleaf : ∀ β, Measurable fun ω => leafMass m ω β) (htot : Measurable (totalMass m)) :
    Measurable fun ω => ∑' α, S.indicator (fun β => leafMass m ω β * (totalMass m ω)⁻¹) α :=
  Measurable.tsum (f := fun α ω =>
      S.indicator (fun β => leafMass m ω β * (totalMass m ω)⁻¹) α)
    fun α => tayIndicator_measurable (S := S) (α := α) hleaf htot

private lemma tayWeight_of_ne (m : Fin r → ℝ) (ω : Forest r)
    (h : totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ⊤) {S : Set (Branches r)}
    (hS : MeasurableSet S) :
    (weights m ω).toMeasure S =
      ∑' α, S.indicator (fun β => leafMass m ω β * (totalMass m ω)⁻¹) α := by
  rw [Parisi.Cascade.weights, dite_eq_left h]
  show (PMF.normalize (leafMass m ω) h.1 h.2).toMeasure S = _
  rw [PMF.toMeasure_apply _ hS]
  have hF : ⇑(PMF.normalize (leafMass m ω) h.1 h.2) =
      fun β => leafMass m ω β * (totalMass m ω)⁻¹ :=
    funext fun β => PMF.normalize_apply ..
  rw [hF]

private lemma tayWeight_of_not (m : Fin r → ℝ) (ω : Forest r)
    (h : ¬(totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ⊤)) (S : Set (Branches r)) :
    (weights m ω).toMeasure S = (diracProba (fun _ : Fin r => (0 : ℕ))).toMeasure S := by
  rw [Parisi.Cascade.weights, dite_eq_right h]

private lemma tayEvent_measurable {m : Fin r → ℝ} (htot : Measurable (totalMass m)) :
    MeasurableSet {ω | totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ⊤} :=
  (htot (measurableSet_singleton (0 : ℝ≥0∞)).compl).inter
    (htot (measurableSet_singleton (⊤ : ℝ≥0∞)).compl)

public theorem TayWeightMap : Parisi.TayWeightMapStatement := by
  classical
  intro r m hleaf htot
  have hcoe : Measurable fun ω => (weights m ω).toMeasure := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    show Measurable fun ω => (weights m ω).toMeasure S
    have hpiece : (fun ω => (weights m ω).toMeasure S) = fun ω =>
        if totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ⊤ then
          ∑' α, S.indicator (fun β => leafMass m ω β * (totalMass m ω)⁻¹) α
        else (diracProba (fun _ : Fin r => (0 : ℕ))).toMeasure S := by
      funext ω
      by_cases h : totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ⊤
      · rw [ite_eq_left h, tayWeight_of_ne m ω h hS]
      · rw [ite_eq_right h, tayWeight_of_not m ω h S]
    rw [hpiece]
    exact Measurable.ite (tayEvent_measurable htot) (tayTsum_measurable S hleaf htot)
      measurable_const
  exact Measurable.subtype_mk (h := fun ω => (weights m ω).2) hcoe

end Parisi.TaylorExpansion.Proofs
