module
public import Parisi.ColumnSwap.Statements.Shorten

public section
namespace Parisi
open Spatial ColumnSwap

theorem csAbsorb_of_product (prod : csProductStatement) : csAbsorbStatement := by
  intro d L r n R C V hC he hV ho
  obtain ⟨U, hv, hw, hm, eq⟩ := prod n R C.width V.width 1 1 C.value V.value
    ⟨C, hC.1, le_rfl, hC.2, rfl⟩ ⟨V, hV.1, le_rfl, hV.2, rfl⟩
  refine ⟨U, ⟨hv, by simpa only [one_mul] using hm⟩, hw, ?_, ?_⟩
  · intro σ z
    simp only [eq, he σ z, ho σ z, mul_neg]
  · rw [eq]
    exact fun _ _ => rfl

theorem csChild_of_local (widths : csCutWidthsStatement) (shape : csCutShapeStatement)
    (loc : csLocalizeStatement) (odd : csOddStatement) (form : csFormBoundStatement)
    (scale : csScaleFormStatement) (normalize : csNormalizeStatement)
    (absorb : csAbsorbStatement) (endAct : csEndActionStatement) (trim : csEndNodeStatement)
    (actMul : csActMulStatement) (actEq : csPieceActionStatement) : csChildStatement := by
  intro d L hd hc N m n v R b s hN c hmem
  obtain ⟨_, _, _, _, hb, hs, ⟨hj, hψ, ho, _⟩, he, hjm, _⟩ := hN
  obtain ⟨hl, hC, hCe, hr, hp, hle, hlt, hw, hstart⟩ :=
    shape _ _ n (2*R) c ((widths N.chain).2 c hmem) he hj
  have rep := loc hd hc c.mid c.right N.input b s n R m hC hr hp (hle.trans hjm.le) hψ hb hs
  have parity := odd hd c.mid c.right N.input b s n (2*R) hCe hr ho
  obtain ⟨t, V, ht, hV, hk, hodd, eq⟩ := normalize form scale _ _ _ _ _ _ rep parity
  have hl' : chainOK c.left (b+b+s) n (localRad m R) := by
    intro C hm
    obtain ⟨⟨valid, massLe⟩, evenC⟩ := hl C hm
    refine ⟨⟨?_, massLe⟩, evenC⟩
    intro a ha
    obtain ⟨u, atSites, count, rad⟩ := valid a ha
    exact ⟨u, atSites, count, fun z hz => (rad z hz).trans (by unfold localRad; omega)⟩
  obtain ⟨T, ⟨hT, hv, hto, htw⟩, hend, hlen, hbeg, hres⟩ :=
    trim absorb endAct _ _ _ _ V hl' hV hodd
  refine ⟨t, T, ht, ⟨⟨hT, hv, hto, ?_⟩, hlen.trans_lt hlt, hend, ?_⟩, ?_⟩
  · unfold Node.width
    unfold Node.width at htw
    omega
  · intro h
    exact ⟨hlen.symm ▸ (hstart h).1, hbeg (hstart h).1 (hstart h).2⟩
  · intro σ z
    rw [hres]
    exact actEq actMul c N.input V b s t eq σ z

theorem csRetain_of_children (widths : csCutWidthsStatement) (children : csChildStatement)
    (collect : csCollectStatement) (cost : csCostStatement) : csRetainStatement := by
  intro d L hd hc N m n v R b s hN
  obtain ⟨l, hm, hp, he⟩ := collect (cuts N.chain) b s N.input (child N (b+b+s) m n R)
    (tailRate d (4*m)) (children hd hc N m n v R b s hN)
  rw [(widths N.chain).1] at hm
  have hw := hN.2.2.2.2.2.2.1.2.2.2
  refine ⟨l, ⟨hm.trans (cost d L m _ v ?_).1, hp⟩, he⟩
  exact (Nat.le_add_right _ _).trans hw

theorem csShorten_of_replacement (ret : csRetainStatement) (totals : csTotalsStatement)
    (form : csFormBoundStatement) (cost : csCostStatement) (res : csResidualStatement) :
    csShortenStatement := by
  intro d L hd hs hc N m n v R b s hN
  obtain ⟨l, hl, he⟩ := ret hd hc N m n v R b s hN
  obtain ⟨_, _, _, _, _, _, ⟨hj, hψ, _, hw⟩, hend, hjm, _⟩ := hN
  have hle : chainWidth N.chain ≤ v := (Nat.le_add_right _ _).trans hw
  have bound := (form n (2*R) N.input hψ.1).2.1
  exact ⟨l, hl, res N l b s _ _ (fun σ z => (bound σ z).trans hψ.2)
    (cost d L m _ v hle).2.1
    (fun σ => (totals hs hc N.chain b s n (2*R) (4*m) hend hj hjm.le σ).2) he⟩

theorem csCorrectionRep_of_local (loc : csLocalizeStatement) (scale : csScaleFormStatement)
    (cost : csCostStatement) : csCorrectionRepStatement := by
  intro d L hd hc N A m n v R b s B F h
  obtain ⟨⟨_, _, _, _, hb, hs, ⟨hj, hψ, _, _⟩, _, hjm, _⟩, _, _, hF, hw, hp, _⟩ := h
  have hF' : F.Small n (2*R) := by
    refine ⟨?_, hF.2⟩
    intro a ha
    obtain ⟨hu, ht, hk, hr⟩ := hF.1 a ha
    exact ⟨hu, ht, hk, fun z hz => (hr z hz).trans (by omega)⟩
  obtain ⟨U, hu, hk, hm, he⟩ := loc hd hc F N.chain N.input b s n R m hF' hj hp hjm.le hψ hb hs
  obtain ⟨V, hv, hvw, hvm, hev⟩ := scale n _ U d.val hu
  have hdpos : 0 < (d.val : ℝ) := by exact_mod_cast d.property
  have hw' : F.width ≤ v := (Nat.le_add_right _ _).trans hw
  refine ⟨V, hv, ?_, ?_, ?_⟩
  · unfold Node.width at hw
    omega
  · rw [hvm, abs_of_pos hdpos]
    exact (mul_le_mul_of_nonneg_left hm hdpos.le).trans (cost d L m _ v hw').2.2
  · intro σ x
    rw [hev, he, mul_div_cancel_left₀ _ hdpos.ne']

theorem csCorrectionError_of_rows (delta : csDeltaStatement) (suffix : csSuffixStatement)
    (form : csFormBoundStatement) (cost : csCostStatement) (row : csRowErrorStatement) :
    csCorrectionErrorStatement := by
  intro d L hc N A m n v R b s B F h σ x
  obtain ⟨⟨_, _, _, _, _, _, ⟨hj, hψ, _, _⟩, _, hjm, _⟩, _, _, hF, hw, hp, _⟩ := h
  have hw' : F.width ≤ v := (Nat.le_add_right _ _).trans hw
  have bound := (form n (2*R) N.input hψ.1).2.1
  have hq := suffix hc N.chain _ n (2*R) (4*m) hj hp hjm.le b s
  refine (row F N.input N.chain b s _ (fun τ y => (bound τ y).trans hψ.2) ?_ σ x).trans
    (cost d L m _ v hw').2.1
  intro τ
  exact delta n R F b s τ _ (dropRate d L (4*m)) hF (by unfold dropRate; positivity)
    (fun z y => (hq τ z y).2)

theorem csCorrection_of_rep (rep : csCorrectionRepStatement) (error : csCorrectionErrorStatement) :
    csCorrectionStatement := by
  intro d L hd hc N A m n v R b s B F h
  obtain ⟨U, hu, hw, hm, he⟩ := rep hd hc N A m n v R b s B F h
  refine ⟨U, hu, hw, hm, fun σ x => ?_⟩
  rw [he]
  exact error hc N A m n v R b s B F h σ x

end Parisi
