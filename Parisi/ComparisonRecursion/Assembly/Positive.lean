module
public import Parisi.ComparisonRecursion.Statements.Positive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crPositive_of_expansion (hp : CRPairStatement) (hm : CRMomentStatement)
    (hpad : CRPadStatement) (hl : CRListStatement) (hs : CRSubtractStatement)
    (he : CRIterationErrorStatement) : CRPositiveStatement := by
  intro p d L c A K h B N F r m n v R hi
  obtain ⟨D, hD, it⟩ := h.iter
  obtain ⟨E, hc, hall, hmass, hval, hw, hcost, herr⟩ := it B N F r m n v R hi
  have hn := h.nums m B.card n v R hi.2.1
  have hd : (0 : ℝ) < d.val := Nat.cast_pos.mpr d.property
  have hU : 0 ≤ budget d K m := le_trans (by norm_num : (0:ℝ) ≤ 16) hn.base
  have hE (i : System) := he d m K D _ hD hn.etaB.1 hn.etaB.2
    (hm p d L c A K h m n v R hn i).1
  have hcap := (hE .original).1
  let S := fun i => evalList E.signals (fun e => pinnedPair p i B F e.chain e.shift.field)
  let T := fun i => expect p i B (fun σ => E.correction.value σ 0)
  have hS (i : System) :
      |S i| ≤ budget d K m * (budget d K m * eta d * g p d L i + crH d K m) := by
    apply hl _ _ _ _ _ (add_nonneg (mul_nonneg (mul_nonneg hU hn.etaB.1) (h.base.grad i))
      (Real.rpow_nonneg hd.le _)) (hmass.trans hcap)
    intro a ha
    obtain ⟨hj, hok, hjoint⟩ := hall a ha
    have z := hp p d L c A K h B m _ _ _ hi.1 (h.wide m _ n v R hi.2.1).2 hn.etaB.1
      F a.2 r (hpad d L F n R c m hi.2.2.2.1) hok hjoint i
    rwa [w, ite_eq_right (Nat.ne_of_gt hj)] at z
  have hZ := ((h.base.sup B).1 (enlarge c m n) (enlarge c m v) (growRadius c m R)).2.1
  apply hs (fun i => N.pin p i B F) S T _ _ _ _ _ _ _ hd hn.base hZ
    (Real.rpow_nonneg hd.le _) (h.base.grad _) (h.base.grad _) hn.etaB.1 _ (hS _) (hS _)
  · exact (h.base.correction B _ _ _ E.correction hval hw).trans
      (mul_le_mul_of_nonneg_right (hcost.trans hcap) hZ)
  · intro i
    have z := (herr i).trans (hE i).2
    simp only [Expansion.pinnedAt, hc, evalList, List.map_nil, List.sum_nil,
      zero_add] at z
    exact z

end Parisi
