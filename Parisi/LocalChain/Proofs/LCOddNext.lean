module

public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi

private theorem lcodd_next_invol {d : Dim} {L : Side} (r z : Torus d L) :
    LCOddD r (LCOddD r z) = z := by
  unfold LCOddD
  exact sub_sub_cancel r z

public theorem LCOddNext : Parisi.LCOddNextStatement := by
  intro d L r b U hb hDb
  funext z
  simp only [LCOddP, LCOddB, Function.comp_apply, Finset.mem_insert]
  by_cases hzb : z = b
  · rw [hzb]
    simp [hb, hDb]
  by_cases hzD : z = LCOddD r b
  · subst hzD
    simp [lcodd_next_invol, hb, hDb]
  have hA : LCOddD r z ≠ b := fun h => hzD (by rw [← h, lcodd_next_invol])
  have hB : LCOddD r z ≠ LCOddD r b := fun h => hzb (by
    have h2 := congrArg (LCOddD r) h
    rw [lcodd_next_invol, lcodd_next_invol] at h2
    exact h2)
  have hsw : Equiv.swap b (LCOddD r b) z = z := Equiv.swap_apply_of_ne_of_ne hzb hzD
  split_ifs <;> first
    | exact (Equiv.swap_apply_of_ne_of_ne hA hB).symm
    | exact hsw.symm
    | (exfalso; tauto)

public theorem _root_.Parisi.LCOddNext : Parisi.LCOddNextStatement :=
  Parisi.LocalChain.Proofs.LCOddNext

end Parisi.LocalChain.Proofs
