module
public import Parisi.Stability.Statements.Moment

namespace Parisi.Stability.Proofs

open MeasureTheory Set

private lemma unit_mem_box (C : Parisi.Local.Radius) (x : Parisi.Box 1) :
    x.val ∈ Icc (-C.val) C.val := by
  have hx : x.val ∈ Icc (-1 : ℝ) 1 := x.property
  have hC : 1 ≤ C.val := C.property
  rw [Set.mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

private lemma clip_unit_val (C : Parisi.Local.Radius) (x : Parisi.Box 1) :
    (Parisi.Local.clip C x.val).val = x.val := by
  unfold Parisi.Local.clip
  rw [projIcc_of_mem _ (unit_mem_box C x)]

private lemma enclose_entry (C : Parisi.Local.Radius) (R : Parisi.Arr) :
    ((Parisi.Local.enclose C R) 0 1).val = (R 0 1).val :=
  clip_unit_val C (R 0 1)

private lemma measurable_clip (C : Parisi.Local.Radius) :
    Measurable (Parisi.Local.clip C) := by
  unfold Parisi.Local.clip
  exact continuous_projIcc.measurable

private lemma measurable_entry_val (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C => (R 0 1).val) :=
  measurable_subtype_coe.comp
    ((measurable_pi_apply 1).comp (measurable_pi_apply 0))

private lemma measurable_enclose (C : Parisi.Local.Radius) :
    Measurable (Parisi.Local.enclose C) := by
  refine Measurable.of_eval fun i => ?_
  refine Measurable.of_eval fun j => ?_
  exact (measurable_clip C).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply i)))

public theorem stabilityEnclose : Parisi.stabilityEncloseStatement := by
  unfold Parisi.stabilityEncloseStatement
  intro C
  refine ⟨measurable_enclose C, fun P => ?_⟩
  unfold Parisi.stabilityEntry
  rw [ProbabilityMeasure.toMeasure_map]
  rw [integral_map (measurable_enclose C).aemeasurable
    (measurable_entry_val C.val).aestronglyMeasurable]
  congr 1
  funext R
  exact enclose_entry C R

end Parisi.Stability.Proofs
