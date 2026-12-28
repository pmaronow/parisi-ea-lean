module
public import Parisi.CascadeMarking.Statements.Moments

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory Parisi.Cascade

private lemma measurable_pathMarks {r : ℕ} {T : Type} [MeasurableSpace T] (α : Branches r) :
    Measurable (pathMarks α : Marks r T → Fin r → T) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (child α i)).comp (measurable_pi_apply i)

private lemma map_pathMarks_markLaw {r : ℕ} {T : Type} [MeasurableSpace T]
    (ν : Fin r → Law T) (α : Branches r) :
    (markLaw ν).toMeasure.map (pathMarks α) = Measure.pi fun i => (ν i).toMeasure := by
  have hcoe : (markLaw ν).toMeasure = Measure.infinitePi fun i : Fin r =>
      Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure :=
    Measure.coe_toProbabilityMeasure _
  have hf : ∀ i : Fin r, Measurable (fun y : Branches (i.val + 1) → T => y (child α i)) :=
    fun i => measurable_pi_apply _
  have h1 := Measure.infinitePi_map_pi (μ := fun i : Fin r =>
      Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure)
    (f := fun (i : Fin r) (y : Branches (i.val + 1) → T) => y (child α i)) hf
  rw [hcoe]
  calc (Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map (pathMarks α)
      = (Measure.infinitePi fun i : Fin r =>
        Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
          (fun x : Marks r T => fun i : Fin r => (fun y : Branches (i.val + 1) → T =>
            y (child α i)) (x i)) := rfl
    _ = Measure.infinitePi fun i : Fin r =>
        (Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).map
          (fun y : Branches (i.val + 1) → T => y (child α i)) := h1
    _ = Measure.infinitePi fun i : Fin r => (ν i).toMeasure := by
        congr 1
        funext i
        exact Measure.infinitePi_map_eval _ _
    _ = Measure.pi fun i => (ν i).toMeasure := Measure.infinitePi_eq_pi _

public theorem PathLaw : Parisi.CascadeMarking.PathLawStatement := by
  intro r T _ ν α
  exact ⟨measurable_pathMarks α, map_pathMarks_markLaw ν α⟩

end Parisi.CascadeMarking.Proofs
