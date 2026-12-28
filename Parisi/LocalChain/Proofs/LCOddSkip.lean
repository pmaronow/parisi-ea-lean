module

public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi

private theorem lcSkip_invol {d : Dim} {L : Side} (r z : Torus d L) :
    LCOddD r (LCOddD r z) = z := by
  unfold LCOddD
  exact sub_sub_cancel r z

private theorem lcSkip_key {d : Dim} {L : Side} (r b : Torus d L) (U : Finset (Torus d L))
    (h : LCOddD r b = b ∨ LCOddD r b ∈ U) (z : Torus d L)
    (hold : ¬ (z ∈ U ∨ LCOddD r z ∈ U)) :
    (z ∈ insert b U ∨ LCOddD r z ∈ insert b U) → LCOddD r z = z := by
  intro hnew
  have hzU : z ∉ U := fun hz => hold (Or.inl hz)
  have hDU : LCOddD r z ∉ U := fun hz => hold (Or.inr hz)
  have hb : z = b ∨ LCOddD r z = b := by
    rcases hnew with h1 | h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact (hzU h2).elim
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact Or.inr h2
      · exact (hDU h2).elim
  rcases h with hfix | hmemU
  · rcases hb with hz | hz
    · rw [hz]
      exact hfix
    · have hzb : z = b := by
        have hi := lcSkip_invol r z
        rw [hz, hfix] at hi
        exact hi.symm
      rw [hz]
      exact hzb.symm
  · rcases hb with hz | hz
    · exact (hold (Or.inr (by rw [hz]; exact hmemU))).elim
    · have hzb : z = LCOddD r b := by
        have hi := lcSkip_invol r z
        rw [hz] at hi
        exact hi.symm
      exact (hold (Or.inl (by rw [hzb]; exact hmemU))).elim

public theorem LCOddSkip : Parisi.LCOddSkipStatement := by
  unfold Parisi.LCOddSkipStatement
  intro d L r b U h
  funext z
  unfold LCOddP
  by_cases hold : z ∈ U ∨ LCOddD r z ∈ U
  · have hnew : z ∈ insert b U ∨ LCOddD r z ∈ insert b U := by
      rcases hold with h' | h'
      · exact Or.inl (Finset.mem_insert_of_mem h')
      · exact Or.inr (Finset.mem_insert_of_mem h')
    split_ifs
    rfl
  · by_cases hnew : z ∈ insert b U ∨ LCOddD r z ∈ insert b U
    · have hk := lcSkip_key r b U h z hold hnew
      split_ifs
      exact hk
    · split_ifs
      rfl

end Parisi.LocalChain.Proofs

public theorem _root_.Parisi.LCOddSkip : Parisi.LCOddSkipStatement :=
  Parisi.LocalChain.Proofs.LCOddSkip
