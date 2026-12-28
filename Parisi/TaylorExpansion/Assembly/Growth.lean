module
public import Parisi.TaylorExpansion.Statements.Growth

public section
namespace Parisi
open Spatial Contracts

theorem tayGFactors_of_stencils
    (hk : TayGKernelStatement) (hw : TayGWeightsStatement)
    (he : TayGRowEqStatement) (hc : TayGStencilStatement)
    (hp : TayGPhiStatement) (ho : TayGRowOddStatement) :
    TayGFactorsStatement := by
  intro hg d L hf b s a n R hs hb hr hi hj
  have K := hk hg d L
  have W := hw d L K s hs
  have E := he d L K s hs
  refine ⟨hp d L hf K b s a n R hb hr hi hj, ?_, ho d L b s E W a⟩
  have h := hc d L hf n (radius s + 1) a.1 a.2 (tayGWeight s) hi hj W.1 W.2.1
  have heq : row s a.1 a.2 = (fun σ x => ∑ z, tayGWeight s z * u σ a.1 a.2 (x+z)) :=
    funext fun σ => funext (E a.1 a.2 σ)
  rw [← heq] at h
  have ht := hf.2.2.2.2.2.2.1 n 1 (radius s + 1) 2 (row s a.1 a.2) b h
  exact hf.1 _ _ _ _ _ _ _ _ _ ht le_rfl le_rfl (by omega) le_rfl

theorem tayGEach_of_split
    (hm : TayGMultiplierStatement) (hi : TayGInputStatement)
    (ha : TayGAppendStatement) (hx : TayGActionStatement) (he : TayGIdentityStatement) :
    TayGEachStatement := by
  intro d L hf hp ht hc hj N m n v R b s hN w hpos hlen hslots
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl 0 hpos)
  | cons a w =>
    obtain ⟨M, hM⟩ := hm d L hf hp ht N m n v R b s hN a w hlen hslots
    have h := hslots a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨f, hF⟩ := hi d L hf hp hc hj b s a (n+4*m) R hN.2.2.2.1
      hN.2.2.2.2.1 hN.2.2.2.2.2.1 h.1 h.2.1
    obtain ⟨hD, hE⟩ := ha d L N m n v R b s hN a w M f hslots hM hF
    exact ⟨tayGChild N M f s, tayGSignal N M b s a, hD, hE,
      he d L (hx d L) N m n R b s a w M f hM hF⟩

theorem tayGrowth_of_leaves
    (hk : TayGKernelStatement) (hw : TayGWeightsStatement)
    (he : TayGRowEqStatement) (hc : TayGStencilStatement)
    (hp : TayGPhiStatement) (ho : TayGRowOddStatement)
    (ht : TayGProductsStatement) (hl : TayGPolyStatement)
    (hm : TayGMultiplierStatement) (hv : TayGConvStatement)
    (hi : TayGInputStatement) (ha : TayGAppendStatement)
    (hx : TayGActionStatement) (hy : TayGIdentityStatement)
    (hz : TayGListStatement) (hb : TayGBudgetStatement) :
    TayGrowthStatement := by
  intro hg d L hs hj hf N m n v R b s hN C W _ hW
  have hfac := tayGFactors_of_stencils hk hw he hc hp ho hg d L hf
  have hprod := ht d L hf hfac
  have hconv := hv d L (hk hg d L) hs
  have hEach := tayGEach_of_split hm hi ha hx hy d L hf hfac hprod hconv hj N m n v R b s hN
  obtain ⟨E, hch, hsi, hD, hS, hval⟩ := hz d L N m n R b s hEach W hW.2
  obtain ⟨P, hP, hwidth, hmass, hpoly⟩ := hl d L hf hprod b s n m R hN.2.2.2.1
    hN.2.2.2.2.1 hN.2.2.2.2.2.1 W (fun a h => (hW.2 a h).2)
  have cost := hb C n m W hW
  refine ⟨E, P, ⟨hch.trans_le cost.2, hsi.trans_le cost.1, hD, hS⟩,
    ⟨hP, hwidth, hmass.trans cost.1⟩, ?_, ?_⟩
  · rw [hpoly]
    exact fun _ _ => rfl
  · rw [hpoly]
    exact hval

end Parisi
