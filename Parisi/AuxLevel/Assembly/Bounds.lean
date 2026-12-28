module
public import Parisi.AuxLevel.Statements.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Parisi
open Spatial

theorem alMeanBound_of_comparison : ALMeanBoundStatement := by
  intro p d L hu hc F hf h1 hF
  unfold alUnit at hu
  have h := hc F F F hf hf hf 1 0 0 (fun z σ => by simpa using (hF z σ).1)
  have h' := hc (fun _ _ => 1) F F h1 hf hf (alN d L) (-1) 0 (fun z σ => by
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (hF z σ).2)
  exact ⟨by simpa using h, by simpa [hu, sub_eq_add_neg] using h'⟩

theorem alSquares_of_norm (hm : ALMeanBoundStatement) (hc : ALCompareStatement)
    (hn : ALPsiNormStatement) : ALSquaresStatement := by
  intro p d L hp hs hi hu j hj
  exact hm p d L hu (hc p d L) _ (hi.square j hj) hi.one fun z σ =>
    ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), hn p d L hp hs j hj z σ⟩

theorem alErrors_of_quadratic (hc : ALCompareStatement) (hq : ALQuadraticStatement)
    (hd : ALDiscriminantStatement) (hr : ALScaleErrorStatement) : ALErrorsStatement := by
  intro p d L hp hu hi hb k hk j hj
  have h := hc p d L _ _ _ (hi.square j hj) (hi.noise j hj k) (hi.noiseSq k)
  have hN : 0 < alN d L := Nat.cast_pos.mpr Fintype.card_pos
  exact hr d L _ hu.2.1 <| hd _ _ _ _ _ hN (hb j hj).2 (hp.2.2.2.1 k hk)
    (fun t => h (t^2) (2*t) 1 (fun z σ => hq d L (psiLevel p j z σ) (projectedDifference k z σ) t))

theorem alEdgeArithmetic_of_bounds : ALEdgeArithmeticStatement := by
  intro a b c m R he hc
  linarith only [he, hc]

theorem alEdges_of_contraction (hl : ALLinearStatement) (ho : ALOrderStatement)
    (hc : ALCombinationStatement) (hp : ALEdgePointStatement)
    (ha : ALEdgeArithmeticStatement) : ALEdgesStatement := by
  intro p d L hs hi hadj j hj
  have hj' := Nat.le_of_lt hj
  have h1 := hi.square j hj'
  have h2 := hi.square (j+1) hj
  have h3 := hi.cross j hj' (j+1) hj
  have hi' := hc p d L _ _ _ h1 h2 h3 1 1 (-2)
  have h := ho p d L _ _ hi' (hi.edge j hj) (hp p d L hs j)
  exact ha _ _ _ _ _ ((hl p d L _ _ _ h1 h2 h3 1 1 (-2)).symm.trans_le h) (hadj j hj)

theorem alTotal_of_edges (hc : ALEndpointsStatement) : ALTotalStatement := by
  intro p d L hp hn hb he
  have hR : 0 ≤ alN d L * alErr d L := by unfold alN alErr; positivity
  exact hc (depth d) (alB p d L) (alM p d L) _ _ hn hR (fun j hj => (hb j hj).1)
    hp.2.2.1 he

theorem alTraceMean_of_pointwise : ALTraceMeanStatement := by
  intro p d L hc hi ho k hk
  have hh := hi.hess k hk
  have h := hc _ _ _ hh (hi.cov k hk) hh (levels d) (-1) 0 (fun z σ => by
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (ho k hk z σ).2)
  simpa [alS, alA, sub_eq_add_neg] using h

theorem alEnergySplit_of_linear : ALEnergySplitStatement := by
  intro p d L hl hi k hk
  have h := hi.cov k hk
  simpa only [alEnergy, alB, alS, alSquare, alCov, one_mul, zero_mul, add_zero] using hl _ _ _ (hi.square k hk) h h 1 1 0

theorem alTraceTotal_of_diagonal (hr : ALTraceRowStatement) (ho : ALTraceOrderStatement)
    (hm : ALMeanBoundStatement) (hc : ALCompareStatement) (hl : ALLinearStatement)
    (ht : ALTraceMeanStatement) (hd : ALDiagonalStatement) (he : ALEnergySplitStatement)
    (hsum : ALTraceSumStatement) : ALTraceTotalStatement := by
  intro p d L hp hs hu hi his hb herr
  have h := ho p d L hp (hr d L hs)
  have hz := Nat.zero_le (depth d)
  have hroot := hm p d L hu (hc p d L) _ (hi.cov 0 hz) hi.one
    (fun z σ => ⟨(h 0 hz z σ).1, hp.2.2.2.2.1 0 hz z σ⟩)
  have hR : 0 ≤ alN d L * alErr d L := by unfold alN alErr; positivity
  exact hsum (depth d) (alB p d L) (alS p d L) (alEnergy p d L) _ _ hR (hb 0 hz).1 hroot.2
    (hd p d L his herr (ht p d L (hc p d L) hi h)) (he p d L (hl p d L) hi)

theorem alProjection_of_totals (hi : ALIntegralsStatement) (hs : ALSamplingStatement)
    (hb : ALSquaresStatement) (he : ALErrorsStatement) (ha : ALAdjacentStatement)
    (hd : ALEdgesStatement) (ht : ALTotalStatement) (hv : ALTraceTotalStatement)
    (hnorm : ALNormalizeStatement) : ALProjectionStatement := by
  intro hm p d L hp hu hsp hn his
  have h := hi hm p d L hp hsp
  obtain ⟨h1, hmass⟩ := hs p d L hp hu
  have hB := hb p d L hp hsp h h1
  have hE := he p d L hp hu h hB
  have hM := ht p d L hp hn hB (hd p d L hsp h (ha p d L his hE))
  have hV := hv p d L hp hsp h1 h his hB hE
  have hN : 0 < alN d L := Nat.cast_pos.mpr Fintype.card_pos
  have hlevel : 0 < (levels d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [hmass]
  exact hnorm _ _ _ _ _ hlevel hN hM hV

end Parisi
