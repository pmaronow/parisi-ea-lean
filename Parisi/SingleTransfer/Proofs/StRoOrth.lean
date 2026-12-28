module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem lin_roUnit_apply {I : Type} [Fintype I] [DecidableEq I]
    (i : I) (z : I → ℝ) :
    Parisi.Local.lin (Parisi.ST.roUnit i) z = z i := by
  unfold Parisi.Local.lin Parisi.ST.roUnit
  simp

private theorem lin_roUnit_roUnit {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    Parisi.Local.lin (Parisi.ST.roUnit i) (Parisi.ST.roUnit j) = Parisi.ST.roUnit i j := by
  rw [lin_roUnit_apply]
  unfold Parisi.ST.roUnit
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

private theorem measurable_lin_rows {I : Type} [Fintype I] (A : I → I → ℝ) :
    Measurable (fun z : I → ℝ => fun i => Parisi.Local.lin (A i) z) := by
  refine Measurable.of_eval (fun i => ?_)
  unfold Parisi.Local.lin
  exact Finset.measurable_sum _ (fun k _ =>
    Measurable.const_mul (measurable_pi_apply k : Measurable fun z : I → ℝ => z k) (A i k))

private theorem lin_roUnit_map_id {I : Type} [Fintype I] [DecidableEq I] :
    (fun z : I → ℝ => fun i => Parisi.Local.lin (Parisi.ST.roUnit i) z) = id := by
  funext z i
  exact lin_roUnit_apply i z

public theorem StRoOrth : Parisi.StRoOrthStatement := by
  unfold Parisi.StRoOrthStatement
  intro hG I _ _ A hA

  have hlaw := hG.2.2.2.2 I I I A (Parisi.ST.roUnit (I := I))
    (fun i j => by
      rw [hA i j]
      exact (lin_roUnit_roUnit i j).symm)
  have h2 := congrArg MeasureTheory.ProbabilityMeasure.toMeasure hlaw
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
    MeasureTheory.ProbabilityMeasure.toMeasure_map, lin_roUnit_map_id,
    Measure.map_id] at h2
  exact ⟨measurable_lin_rows A, h2⟩

end Parisi.SingleTransfer.Proofs
