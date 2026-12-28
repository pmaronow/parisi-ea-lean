module
public import Parisi.AuxKernel.Statements.Kernel

namespace Parisi.AuxKernel.Proofs

open MeasureTheory Parisi.Spatial Parisi.Cascade

private lemma measurable_mark_apply (d : Dim) (L : Side) (α : Leaves d)
    (i : Fin (depth d)) (x : Torus d L) :
    Measurable fun τ : Tree d L => pathMarks α τ.2 i x :=
  (measurable_pi_apply x).comp
    ((measurable_pi_apply (child α i)).comp ((measurable_pi_apply i).comp measurable_snd))

private lemma pathAt_last {d : Dim} {L : Side} (z : Path d L) (x : Torus d L) :
    pathAt z (depth d) x = Real.sqrt (delta d) * ∑ i, z i x := by
  unfold pathAt
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private lemma measurable_leafField_apply (d : Dim) (L : Side) (α : Leaves d)
    (x : Torus d L) : Measurable fun τ : Tree d L => leafField τ α x := by
  have h : (fun τ : Tree d L => leafField τ α x) =
      fun τ : Tree d L => Real.sqrt (delta d) * ∑ i, pathMarks α τ.2 i x :=
    funext fun τ : Tree d L => pathAt_last (pathMarks α τ.2) x
  rw [h]
  exact (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_mark_apply d L α i x).const_mul _

public theorem AKTwistMeas : Parisi.AKTwistMeasStatement := by
  intro d L a σ α
  unfold twist
  exact Finset.measurable_sum Finset.univ fun x _ =>
    ((measurable_leafField_apply d L α x).const_mul _).mul_const _

end Parisi.AuxKernel.Proofs
