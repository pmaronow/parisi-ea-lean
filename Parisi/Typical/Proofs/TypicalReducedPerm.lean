module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory

private lemma measurable_perm_array {X : Type} [MeasurableSpace X] (e : Equiv.Perm ℕ) :
    Measurable (fun (R : ℕ → ℕ → X) (i j : ℕ) => R (e i) (e j)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private lemma shrink_comp_perm {c : ℝ} (e : Equiv.Perm ℕ) :
    (fun (R : Parisi.Arr) (i j : ℕ) => R (e i) (e j)) ∘ Parisi.Typical.shrink (c := c) =
      Parisi.Typical.shrink ∘ (fun (R : Parisi.Overlaps c) (i j : ℕ) => R (e i) (e j)) := rfl

public theorem TypicalReducedPerm : Parisi.TypicalReducedPermStatement := by
  intro c P hP hs e
  have hsm : Measurable (Parisi.Typical.shrink (c := c)) := hs.measurable
  have hfm : Measurable (fun (R : Parisi.Overlaps c) (i j : ℕ) => R (e i) (e j)) :=
    measurable_perm_array e
  have hgm : Measurable (fun (R : Parisi.Arr) (i j : ℕ) => R (e i) (e j)) :=
    measurable_perm_array e

  have hPe : P.toMeasure.map (fun (R : Parisi.Overlaps c) (i j : ℕ) => R (e i) (e j)) =
      P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hP.2 e)
  unfold Parisi.Typical.reduced
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hgm hsm, shrink_comp_perm, ← Measure.map_map hsm hfm, hPe]

end Parisi.Typical.Proofs
