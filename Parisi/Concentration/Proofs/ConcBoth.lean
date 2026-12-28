module
public import Parisi.Concentration.Statements.Tails

namespace Parisi.Concentration.Proofs

open MeasureTheory

private lemma concCenter_neg_eq {X : Type} [MeasurableSpace X] (P : Law X) (f : X → ℝ) (x : X) :
    Parisi.concCenter P (fun y => -f y) x = -Parisi.concCenter P f x := by
  unfold Parisi.concCenter
  rw [integral_neg]
  ring

private lemma abs_event_subset {X : Type} (c : X → ℝ) (t : ℝ) :
    {x | t ≤ |c x|} ⊆ {x | t ≤ c x} ∪ {x | t ≤ -c x} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
  rw [abs_eq_max_neg, le_max_iff] at hx
  exact hx

public theorem ConcBoth : Parisi.ConcBothStatement := by
  unfold Parisi.ConcBothStatement
  intro n Q f L _hf hUp hDown t ht
  have hUp' : Q.toMeasure.real {x | t ≤ Parisi.concCenter Q f x}
      ≤ Real.exp (-(t ^ 2) / (2 * L ^ 2)) := hUp t ht
  have hDown' : Q.toMeasure.real {x | t ≤ Parisi.concCenter Q (fun y => -f y) x}
      ≤ Real.exp (-(t ^ 2) / (2 * L ^ 2)) := hDown t ht
  have hset : {x | t ≤ Parisi.concCenter Q (fun y => -f y) x}
      = {x | t ≤ -Parisi.concCenter Q f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, concCenter_neg_eq]
  rw [hset] at hDown'
  calc Q.toMeasure.real {x | t ≤ |Parisi.concCenter Q f x|}
      ≤ Q.toMeasure.real ({x | t ≤ Parisi.concCenter Q f x}
          ∪ {x | t ≤ -Parisi.concCenter Q f x}) :=
        measureReal_mono (abs_event_subset _ _)
    _ ≤ Q.toMeasure.real {x | t ≤ Parisi.concCenter Q f x}
          + Q.toMeasure.real {x | t ≤ -Parisi.concCenter Q f x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * L ^ 2)) + Real.exp (-(t ^ 2) / (2 * L ^ 2)) :=
        add_le_add hUp' hDown'
    _ = 2 * Real.exp (-(t ^ 2) / (2 * L ^ 2)) := (two_mul _).symm

end Parisi.Concentration.Proofs
