module
public import Parisi.ExchangeScore.Statements.Orders

public section
namespace Parisi
open Spatial

theorem xsCompare_of_samples (hn : XsNiceStatement) (hp : XsMeasureStatement)
    (hm : XsSampleStatement) (hc : XsCompareSampleStatement) : XsCompareStatement := by
  intro rep p d L aux i B x s n m F G hF hG C hC bound θ
  have u := hn d L n F hF
  have v := hn d L m G hG
  have ok := hm rep p d L aux (hp d L).2 (swappedProfile x s θ) i B
  exact hc d L p (swappedProfile x s θ) i B F G u v (ok F u) (ok G v) C hC bound

theorem xsDomination_of_speed (hslot : XsScoreSlotsStatement) (hzero : XsStartStatement)
    (hs : XsSpeedStatement) (hg : XsGronwallStatement) : XsDominationStatement := by
  intro p d L i B x s small cmp deriv U hU hpos θ hθ
  have D := deriv 2 U (by norm_num) hU
  have bound := hs p d L i B x s small cmp U hU hpos (hslot d L x s 2 U hU)
  have h := hg _ _ (32*p.t) (mul_nonneg (by norm_num) p.ht.le) D (fun r _ => bound r) θ hθ
  rw [hzero p d L i B x s U] at h
  exact h

theorem xsOrders_of_chain (hslot : XsScoreSlotsStatement) (hi : XsIterSlotsStatement)
    (hs : XsIterStepStatement) (hc : XsIterChainStatement) (hb : XsIterSizeStatement)
    (ht : XsTermBoundStatement) : XsOrdersStatement := by
  intro p d L i B x s small cmp deriv n U hn hU
  have slots := hi d L x s (hslot d L x s) n U hU
  have start : xsIter n 0 x s U = U := by
    funext σ
    simp [xsIter]
  have init : xsTerm p i B x s n U 0 = along p i B x s U := by
    funext θ
    simp [xsTerm, start]
  have chain := hc _ _ init (hs p d L i B x s deriv n U hn slots)
  refine ⟨slots, fun j => ⟨(chain j).1, ?_⟩⟩
  intro θ hθ
  have eq := (chain j).2 θ hθ
  refine ⟨eq, ?_⟩
  rw [eq]
  exact ht p d L i B x s cmp n j U hU slots (hb d L x s small n j U) θ

end Parisi
