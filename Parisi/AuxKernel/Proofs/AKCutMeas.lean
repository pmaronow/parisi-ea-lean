module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory Set
open Parisi Parisi.Cascade

private lemma akBox_measurableSet (r n : ℕ) : MeasurableSet (akBox r n) :=
  (Set.to_countable (akBox r n)).measurableSet

private lemma akCut_toMeasure_apply (r n : ℕ) (w : Law (Branches r))
    (s : Set (Branches r)) :
    (akCut w n).toMeasure s =
      if w.toMeasure (akBox r n) = 0 then (diracProba (fun _ : Fin r => (0 : ℕ))).toMeasure s
      else (w.toMeasure (akBox r n))⁻¹ * w.toMeasure (akBox r n ∩ s) := by
  classical
  by_cases h : w.toMeasure (akBox r n) = 0
  · simp [akCut, h]
  · have e : akCut w n =
        ⟨(w.toMeasure)[|akBox r n], cond_isProbabilityMeasure h⟩ := by
      unfold akCut
      simp only [h, ↓reduceDIte]
      rfl
    simp only [h, ↓reduceIte]
    rw [e]
    exact cond_apply (akBox_measurableSet r n) _ _

private lemma measurable_eval_law (r : ℕ) (s : Set (Branches r)) (hs : MeasurableSet s) :
    Measurable fun w : Law (Branches r) => w.toMeasure s :=
  (Measure.measurable_coe hs).comp measurable_subtype_coe

private lemma measurable_akCut_toMeasure (r n : ℕ) :
    Measurable fun w : Law (Branches r) => (akCut w n).toMeasure := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  simp only [akCut_toMeasure_apply]
  have hB : MeasurableSet (akBox r n) := akBox_measurableSet r n
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurable_eval_law r (akBox r n) hB) (measurableSet_singleton _)
  · exact Measurable.mul ((measurable_eval_law r _ hB).inv)
      (measurable_eval_law r _ (hB.inter hs))

public theorem AKCutMeas : Parisi.AKCutMeasStatement := by
  unfold AKCutMeasStatement
  intro r n
  have key : (fun w : Law (Branches r) => akCut w n) =
      fun w => (⟨(akCut w n).toMeasure, (akCut w n).property⟩ : Law (Branches r)) := rfl
  rw [key]
  exact (measurable_akCut_toMeasure r n).subtype_mk

end Parisi.AuxKernel.Proofs
