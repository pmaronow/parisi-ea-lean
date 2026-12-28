module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

open Parisi

private theorem tpSpinShift_neg_left {d : Dim} {L : Side} (a : Torus d L) :
    Function.LeftInverse (tpSpinShift (-a)) (tpSpinShift a) := by
  intro σ
  funext x
  show σ (a + (-a + x)) = σ x
  rw [add_neg_cancel_left]

private theorem tpSpinShift_neg_right {d : Dim} {L : Side} (a : Torus d L) :
    Function.RightInverse (tpSpinShift (-a)) (tpSpinShift a) := by
  intro σ
  funext x
  show σ (-a + (a + x)) = σ x
  rw [neg_add_cancel_left]

private theorem tpSpinShift_measurable {d : Dim} {L : Side} (a : Torus d L) :
    Measurable (tpSpinShift a) := by
  refine Measurable.of_eval (fun x => ?_)
  exact measurable_pi_apply (a + x)

public theorem tpShiftPerm : Parisi.tpShiftPermStatement := by
  unfold Parisi.tpShiftPermStatement
  intro d L a
  refine ⟨⟨?_, ?_⟩, tpSpinShift_measurable a⟩
  · exact Function.LeftInverse.injective (tpSpinShift_neg_left a)
  · exact Function.RightInverse.surjective (tpSpinShift_neg_right a)

end Parisi.TorusProfile.Proofs
