module
public import Parisi.LocalChain.Statements.Forms

namespace Parisi.LocalChain.Proofs

private theorem swap_translate_apply {d : Dim} {L : Side} (x b c z : Torus d L) :
    Equiv.swap (x + b) (x + c) (x + z) = x + Equiv.swap b c z := by
  by_cases hb : z = b
  · rw [hb, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hc : z = c
    · rw [hc, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have h1 : x + z ≠ x + b := fun h => hb (add_left_cancel h)
      have h2 : x + z ≠ x + c := fun h => hc (add_left_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hb hc]

private theorem reflect_arg {d : Dim} {L : Side} (x b z : Torus d L) :
    x + (b - z) = x + x + b - (x + z) := by
  abel

public theorem LCFormMoveStep : Parisi.LCFormMoveStepStatement := by
  intro hPull
  unfold Parisi.LCFormMoveStatement
  unfold Parisi.LCFormPullStatement at hPull
  intro d L F b c σ x
  refine ⟨?_, ?_, ?_⟩
  · rw [show (Parisi.lcShift b F).value σ x
          = (Parisi.lcPull (fun y => b + y) F).value σ x from rfl,
        (hPull F (fun y => b + y)).2.1 σ x]
    show (F.atoms.map fun a => a.scalar * a.test fun i z => σ i (x + (b + z))).sum
        = (F.atoms.map fun a => a.scalar * a.test fun i z => σ i (x + b + z)).sum
    simp only [add_assoc]
  · rw [show (Parisi.lcFlip b F).value σ x
          = (Parisi.lcPull (fun y => b - y) F).value σ x from rfl,
        (hPull F (fun y => b - y)).2.1 σ x]
    show (F.atoms.map fun a => a.scalar * a.test fun i z => σ i (x + (b - z))).sum
        = (F.atoms.map fun a => a.scalar * a.test fun i z => σ i (x + x + b - (x + z))).sum
    simp only [reflect_arg]
  · rw [show (Parisi.lcSwap b c F).value σ x
          = (Parisi.lcPull (Equiv.swap b c) F).value σ x from rfl,
        (hPull F (Equiv.swap b c)).2.1 σ x]
    show (F.atoms.map fun a => a.scalar * a.test fun i z => σ i (x + Equiv.swap b c z)).sum
        = (F.atoms.map fun a => a.scalar * a.test fun i z =>
            σ i (Equiv.swap (x + b) (x + c) (x + z))).sum
    simp only [swap_translate_apply]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFormMoveStep : Parisi.LCFormMoveStepStatement :=
  Parisi.LocalChain.Proofs.LCFormMoveStep
