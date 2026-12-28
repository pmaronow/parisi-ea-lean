module
public import Parisi.CavityApproximation.Statements.Selection

namespace Parisi.CavityApproximation.Proofs

private theorem caPairPerm_aux (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    ∃ e : Equiv.Perm ℕ, e 0 = i.val ∧ e 1 = j.val := by
  have hji : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have ha0 : Equiv.swap 0 i.val 0 = i.val := Equiv.swap_apply_left _ _
  have hne : Equiv.swap 0 i.val 1 ≠ i.val := by
    intro h
    have h10 : Equiv.swap 0 i.val 1 = Equiv.swap 0 i.val 0 := by
      rw [h, ha0]
    exact one_ne_zero ((Equiv.swap 0 i.val).injective h10)
  refine ⟨(Equiv.swap 0 i.val).trans (Equiv.swap (Equiv.swap 0 i.val 1) j.val), ?_, ?_⟩
  · rw [Equiv.trans_apply, ha0]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hji
  · rw [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

public theorem caPairPerm : Parisi.caPairPermStatement := by
  unfold Parisi.caPairPermStatement
  intro m i j hij
  obtain ⟨e, h0, h1⟩ := caPairPerm_aux m i j hij
  refine ⟨e, fun k => ?_⟩
  unfold Parisi.caPair
  rcases k with ⟨_ | _ | k, hk⟩
  · simpa using h0
  · simpa using h1
  · omega

end Parisi.CavityApproximation.Proofs
