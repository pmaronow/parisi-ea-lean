module
public import Parisi.OddExpansion.Statements.Budgets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
namespace Parisi
open Spatial

private theorem oeCost_le_of_word (hw : oeWordStatement)
    (c : ℝ) (n m : ℕ) (hc : 0 < c) (hn : 1 ≤ n) (hm : 4 ≤ m) :
    wordCost c n m ≤ wordCost (oeCost c) n m := by
  have h := (hw c n m hc hn hm).1
  have h0 : 0 ≤ wordCost c n m := by unfold wordCost; positivity
  linarith

theorem oeMerge_of_halfMass (hw : oeWordStatement) (hr : oeRulesStatement)
    (hmass : oeHalfMassStatement) (hmono : oeNodeMonoStatement) : oeMergeStatement := by
  intro d L S T N M r c m n v R hc hm hn hJ hwidth hs ht
  have rules := hr d L (1/2) (1/2) S T
  obtain ⟨hg, hl⟩ := hmass d L S T M r c m n v R hs ht rules
  rw [hJ] at hg hl
  refine ⟨?_, ?_, ?_⟩
  · rw [one_mul]
    exact hg.trans (oeCost_le_of_word hw c n m hc hn hm)
  · rwa [one_mul]
  · intro z hz
    rcases rules.1.1 z hz with ⟨u, hu, eu⟩ | ⟨u, hu, eu⟩
    · obtain ⟨ho, hj, hend⟩ := hs.2.2 u hu
      rw [eu, ← hJ]
      exact ⟨hmono d L _ r n M.width (8*R+4*m) _ _ _ (by omega) (by omega) (by omega) ho,
        hend, Or.inr hj⟩
    · obtain ⟨ho, hj, hend, _⟩ := ht.2.2.1 u hu
      rw [eu, ← hJ]
      exact ⟨hmono d L _ r _ _ _ _ _ _ le_rfl (Nat.add_le_add_right hwidth _) le_rfl ho,
        hend, Or.inl hj⟩

theorem oeMergePin_of_shape_mass (hw : oeWordStatement) (hr : oeRulesStatement)
    (hv : oeValidMonoStatement) (hsig : oeHalfPinShapeStatement) (hmass : oeHalfPinMassStatement) :
    oeMergePinStatement := by
  intro d L S T N M r c m n v R b hc hm hn hwidth hp hj hs ht hpos hS hsW hsM hT htW htM
  have rules := hr d L (1/2) (1/2) S T
  obtain ⟨hk, hz⟩ := hsig d L S T N M r c m n v R hwidth hp hj hs ht hpos rules
  obtain ⟨ha, hb⟩ := hmass d L S T m n v b c (oeCost c) hs.1 ht.2.1 hsM htM
    (oeCost_le_of_word hw c n m hc hn hm) (hw c n m hc hn hm).2.2 rules
  have hsV := hv d L S.correction n (8*R+4*m) (n+4*m) (8*R+4*m+3) (by omega) (by omega) hS
  refine ⟨hk, hz, ?_, rules.2.2.2.2 _ _ hsV hT, ?_, ?_⟩
  · rwa [one_mul]
  · exact max_le (hsW.trans (Nat.le_add_right _ _)) (htW.trans (by omega))
  · rwa [one_mul]

end Parisi
