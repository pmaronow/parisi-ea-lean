module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

open Set

private theorem gfRoll_shift_aux
    (hS : Parisi.Contracts.ScalarSmoothingStatement)
    (hL : Parisi.GFRollLipStatement)
    (f : ℝ → ℝ) (c : ℝ) (hf : LipschitzWith 1 f) :
    ∀ (r : ℕ) (m v : Fin r → ℝ), Parisi.Cascade.ValidLevels m → (∀ j, 0 ≤ v j) →
      Parisi.gfRoll r m v (fun x => f x + c) = fun x => Parisi.gfRoll r m v f x + c := by
  intro r
  induction r with
  | zero =>
    intro m v _ _
    rfl
  | succ n ih =>
    intro m v hm hv
    have hmt : Parisi.Cascade.ValidLevels (Fin.tail m) := by
      refine ⟨?_, fun i => hm.2 i.succ⟩
      intro a b hab
      exact hm.1 (Fin.succ_lt_succ_iff.mpr hab)
    have hvt : ∀ j, 0 ≤ Fin.tail v j := fun j => hv j.succ
    have hIH := ih (Fin.tail m) (Fin.tail v) hmt hvt
    have hLip : LipschitzWith 1 (Parisi.gfRoll n (Fin.tail m) (Fin.tail v) f) :=
      hL hS n (Fin.tail m) (Fin.tail v) f hmt hvt hf
    have hθ : m 0 ∈ Icc (0 : ℝ) 1 := ⟨(hm.2 0).1.le, (hm.2 0).2.le⟩
    have hs : 0 ≤ v 0 := hv 0
    have hsh := (hS.2 (m 0) hθ (v 0) hs _ hLip).2.2.1
    show Parisi.smooth (m 0) (v 0)
        (Parisi.gfRoll n (Fin.tail m) (Fin.tail v) (fun x => f x + c))
      = fun x => Parisi.smooth (m 0) (v 0) (Parisi.gfRoll n (Fin.tail m) (Fin.tail v) f) x + c
    rw [hIH]
    funext h
    exact hsh c h

public theorem GFRollShift : Parisi.GFRollShiftStatement := by
  intro hS hL r m v f c hm hv hf
  exact gfRoll_shift_aux hS hL f c hf r m v hm hv

end Parisi.GuerraFinite.Proofs
