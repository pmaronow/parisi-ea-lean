module
public import Parisi.ComparisonRecursion.Statements.Path

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crTop_of_domination (hw : CRWordsStatement) (hp : CRPathPairStatement)
    (hs : CRMaxScoreStatement) (hj : CRMaxJetStatement) (hd : CRDominateStatement)
    (hc : CRPairCountStatement) (ht : CRTopSumStatement) : CRTopStatement := by
  intro p d L B c A K m n v R h b s F hmv hf i θ hθ
  have hjets := hw.jets p d L h.data.geo n v R m B b s F hmv hf (2*m) le_rfl
  have hfirst := hw.first d L _ _ _ _ _ hjets
  rw [show n+2*(2*m) = n+4*m by omega] at hfirst
  exact ht d L (crAvg p (swappedProfile b s θ) i B)
    (h.data.base.laws _ _ _) b s m (n+4*m) _ (budget d K m)
    (Real.rpow d.val (-(m:ℝ))) hfirst (le_trans (by norm_num : (0:ℝ) ≤ 16) h.num.base)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hc p d K m n v R h.num)
    (hp p d L B c A K m n v R h b s hmv i θ hθ)
    (hd hw hs hj p d L b s F n m _ h.num.range.1 hf.1 h.num.word)

theorem crSwap_of_path (hw : CRWordsStatement) (hz : CRJetZeroStatement)
    (ht : CRTopStatement) (hd : CRDerivativeStatement) (hm : CRMeanStatement)
    (hc : CRPathCostStatement) : CRSwapStatement := by
  intro p d L B c A K m n v R h b s F hmv hf
  obtain ⟨hend, hpath⟩ := hd hw p d L B c A K m n v R h b s F hmv hf
  obtain ⟨hx, hy, hcost⟩ := hc p d L B c A K m n v R h
  have hm4 := h.num.range.1
  have hm1 : 1 ≤ 2*m := by omega
  have he := (hpath 0 hm1).1
  rw [crJet] at he
  rw [← hend, ← he]
  refine le_trans (hm (crPath p B b s n F) (2*m) _ _ hm1 hx hy
    (fun j hj => (hpath j hj).2) ?_ ?_) hcost
  · intro j hj hj'
    rw [(hpath j hj').1]
    exact hz p d L B c A K m n v R h b s F hmv hf j hj hj'
  · intro θ hθ
    have t := ht p d L B c A K m n v R h b s F hmv hf
    exact ((abs_sub _ _).trans (add_le_add (t .original θ hθ) (t .auxiliary θ hθ))).trans_eq
      (two_mul _).symm

end Parisi
