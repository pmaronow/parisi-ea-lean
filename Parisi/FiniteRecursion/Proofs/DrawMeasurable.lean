module
public import Parisi.FiniteRecursion.Statements.Experiment

open MeasureTheory
open Parisi Parisi.Cascade Parisi.FiniteRecursion

namespace Parisi.FiniteRecursion.Proofs

private lemma oneDraw_apply_eq_tsum (p : Parameters) (r : ℕ) (q : Grid r) (D : Env r)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hg : Measurable (fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2)) :
    (oneDraw p q D : Measure ℝ) B =
      ∑' α : Branches r, (normal.toMeasure) ((fun e : ℝ => readout p q D.1 D.2.2 α e) ⁻¹' B) *
        (D.2.1.toMeasure) {α} := by
  have hS : MeasurableSet ((fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2) ⁻¹' B) :=
    hg hB
  have hmap : (oneDraw p q D : Measure ℝ) =
      (D.2.1.toMeasure.prod normal.toMeasure).map
        (fun u : Branches r × ℝ => readout p q D.1 D.2.2 u.1 u.2) := rfl
  rw [hmap, Measure.map_apply hg hB, Measure.prod_apply hS, lintegral_countable']
  rfl

private lemma section_mass_measurable (p : Parameters) (r : ℕ) (q : Grid r)
    (h1 : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      readout p q v.1 v.2.1 v.2.2.1 v.2.2.2))
    (B : Set ℝ) (hB : MeasurableSet B) (α : Branches r) :
    Measurable (fun D : Env r =>
      (normal.toMeasure) ((fun e : ℝ => readout p q D.1 D.2.2 α e) ⁻¹' B)) := by
  have hg : Measurable (fun w : Env r × ℝ =>
      ((w.1.1, w.1.2.2, α, w.2) : ℝ × Marks r ℝ × Branches r × ℝ)) := by
    fun_prop
  have hm : Measurable (fun w : Env r × ℝ => readout p q w.1.1 w.1.2.2 α w.2) :=
    h1.comp hg
  have hT : MeasurableSet {w : Env r × ℝ | readout p q w.1.1 w.1.2.2 α w.2 ∈ B} :=
    hm hB
  exact measurable_measure_prodMk_left hT

private lemma oneDraw_mass_measurable (p : Parameters) (r : ℕ) (q : Grid r)
    (h1 : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      readout p q v.1 v.2.1 v.2.2.1 v.2.2.2))
    (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (fun D : Env r => (oneDraw p q D : Measure ℝ) B) := by
  have hg : ∀ D : Env r, Measurable (fun u : Branches r × ℝ =>
      readout p q D.1 D.2.2 u.1 u.2) := by
    intro D
    have hc : Measurable (fun u : Branches r × ℝ =>
        ((D.1, D.2.2, u.1, u.2) : ℝ × Marks r ℝ × Branches r × ℝ)) := by
      fun_prop
    exact h1.comp hc
  have heq : (fun D : Env r => (oneDraw p q D : Measure ℝ) B) =
      fun D : Env r => ∑' α : Branches r,
        (normal.toMeasure) ((fun e : ℝ => readout p q D.1 D.2.2 α e) ⁻¹' B) *
          (D.2.1.toMeasure) {α} :=
    funext fun D => oneDraw_apply_eq_tsum p r q D B hB (hg D)
  rw [heq]
  refine Measurable.tsum fun α => ?_
  have hν1 : Measurable (fun D : Env r => D.2.1.toMeasure) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hν : Measurable (fun D : Env r => (D.2.1.toMeasure) {α}) :=
    (Measure.measurable_coe (measurableSet_singleton α)).comp hν1
  exact (section_mass_measurable p r q h1 B hB α).mul hν

public theorem DrawMeasurable : Parisi.FiniteRecursion.DrawMeasurableStatement := by
  intro h p r q
  have h1 : Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      readout p q v.1 v.2.1 v.2.2.1 v.2.2.2) := (h p r q).1
  have hcoe : Measurable (fun D : Env r => (oneDraw p q D : Measure ℝ)) :=
    Measure.measurable_of_measurable_coe _ fun B hB => oneDraw_mass_measurable p r q h1 B hB
  exact hcoe.subtype_mk

end Parisi.FiniteRecursion.Proofs
