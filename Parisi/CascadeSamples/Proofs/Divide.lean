module
public import Parisi.CascadeSamples.Statements.Forest

open MeasureTheory OAI.IsingPerceptron Parisi.Cascade
open scoped ENNReal

namespace Parisi.CascadeSamples.Proofs

private abbrev DivIdx (r : ℕ) := Option (ℕ × ℕ × Address r)

private noncomputable abbrev childMeas (r : ℕ) (b : ℕ → ℝ) (t : ℕ × ℕ × Address r) :
    Measure Cloud :=
  (arrivals (shiftB b t.2.2.1.val)).toMeasure

private instance childMeas_prob (r : ℕ) (b : ℕ → ℝ) (t : ℕ × ℕ × Address r) :
    IsProbabilityMeasure (childMeas r b t) := by
  unfold childMeas
  infer_instance

private instance childMeas_sfinite (r : ℕ) (b : ℕ → ℝ) :
    SFinite (Measure.infinitePi (childMeas r b)) := by
  have : IsProbabilityMeasure (Measure.infinitePi (childMeas r b)) := inferInstance
  infer_instance

private theorem divide_index_eq (r : ℕ) (b : ℕ → ℝ) :
    (fun i : DivIdx r => (arrivals (b (location r i).1.val)).toMeasure) =
      fun i : DivIdx r => i.elim (arrivals (b 0)).toMeasure (childMeas r b) := by
  funext i
  cases i with
  | none => rfl
  | some t =>
    rcases t with ⟨k, l, p⟩
    rfl

private theorem flat_pull (r : ℕ) (b : ℕ → ℝ) (hl : Function.Injective (location r)) :
    (flatLaw (r+1) b).map (fun g (i : DivIdx r) => g (location r i)) =
      Measure.infinitePi (fun i : DivIdx r => (arrivals (b (location r i).1.val)).toMeasure) := by
  unfold flatLaw
  exact Measure.map_infinitePi_infinitePi_of_inj hl

private theorem child_curry (r : ℕ) (b : ℕ → ℝ) :
    MeasurePreserving (fun q : ℕ × ℕ × Address r → Cloud => fun i j k => q (i, j, k))
      (Measure.infinitePi (childMeas r b))
      (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => flatLaw r (shiftB b)))) := by
  refine ⟨by fun_prop, ?_⟩
  unfold flatLaw
  exact infinitePi_triple_curry
    (fun (_ _ : ℕ) (k : Address r) => (arrivals (shiftB b k.1.val)).toMeasure)

public theorem Divide : Parisi.CascadeSamples.DivideStatement := by
  intro r hl b

  have hΦ : MeasurePreserving (fun g : Address (r+1) → Cloud => fun i : DivIdx r => g (location r i))
      (flatLaw (r+1) b)
      (Measure.infinitePi (fun i : DivIdx r => i.elim (arrivals (b 0)).toMeasure (childMeas r b))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [flat_pull r b hl, divide_index_eq r b]

  have hSo : MeasurePreserving (fun h : DivIdx r → Cloud => (h none, fun i => h (some i)))
      (Measure.infinitePi (fun i : DivIdx r => i.elim (arrivals (b 0)).toMeasure (childMeas r b)))
      ((arrivals (b 0)).toMeasure.prod (Measure.infinitePi (childMeas r b))) :=
    ⟨by fun_prop, infinitePi_option_split _ _⟩
  have hP := (MeasurePreserving.id (arrivals (b 0)).toMeasure).prod (child_curry r b)
  have hF := (hP.comp hSo).comp hΦ
  exact hF

end Parisi.CascadeSamples.Proofs
