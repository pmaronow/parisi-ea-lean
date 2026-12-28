module
public import Parisi.PinnedPairing.Statements.Nodes

public section
namespace Parisi
open Spatial

theorem ppSmall_of_le {d : Dim} {L : Side} {F : Form d L} {n l R S : ℕ}
    (h : F.Small n R) (hn : n ≤ l) (hR : R ≤ S) : F.Small l S := by
  refine ⟨?_, h.2⟩
  intro a ha
  obtain ⟨hu, ht, hw, hr⟩ := h.1 a ha
  exact ⟨hu, fun σ τ he => ht σ τ fun j hj => he j (lt_of_lt_of_le hj hn), hw,
    fun x hx => (hr x hx).trans hR⟩

theorem ppShift_of_le {d : Dim} {L : Side} {T : Shift d L} {r : Torus d L} {n R S : ℕ}
    (h : T.OK r n R) (hr : R ≤ S) : T.OK r n S :=
  ⟨h.1, h.2.1, h.2.2.1.trans hr, h.2.2.2.1.trans hr, h.2.2.2.2⟩

theorem ppOrdinaryNode_of_forms (hitsOK : ppHitsStatement) (attach : ppAttachStatement)
    (odd : ppOddFormStatement) (rev : ppReverseStatement) : ppOrdinaryNodeStatement := by
  intro d L B m n v R k F e r geo near small ok width
  have hr : radius r ≤ 3*R := by
    rw [← ok.2.2.2.2.1]
    have h₁ := geo.2.1 e.shift.b e.shift.b
    have h₂ := geo.2.1 (e.shift.b + e.shift.b) e.shift.s
    have h₃ := ok.2.2.2.2.2.1
    have h₄ := ok.2.2.2.2.2.2.1
    omega
  obtain ⟨hu, ht, _⟩ := hitsOK B n k
  obtain ⟨G, hg, wg, eg⟩ := attach F B n k R small near hu ht
  obtain ⟨H, hh, wh, eh, ho⟩ := odd G r (n+k) (R+3) geo hg
  obtain ⟨hc, hl, hw⟩ := rev e.chain r n k R ok.1
  refine ⟨by omega, ⟨e.chain.reverse, H⟩, ⟨hc, ppSmall_of_le hh le_rfl (by omega), ho, ?_⟩,
    rfl, hl, eh.trans (congrArg (ppOdd r) eg)⟩
  change chainWidth e.chain.reverse + H.width ≤ _
  omega

theorem ppCrossNode_of_forms (hitsOK : ppHitsStatement) (even : ppEvenMaskStatement)
    (half : ppHalfStatement) : ppCrossNodeStatement := by
  intro d L B v R k geo near symm hv
  obtain ⟨ha, G, hg, wg, eg, ho⟩ := half d L geo
  obtain ⟨hu, ht, _⟩ := hitsOK B 2 k
  obtain ⟨hs, he⟩ := even B k near symm hu ht
  have hr : 3 ≤ 4*R+3 := by omega
  have hc : chainOK (ppMixedWord B k) (unit d L) (2+k) (4*R+3) := by
    intro C hC
    have eq : C = ppMask B 2 k := by simpa [ppMixedWord] using hC
    subst C
    exact ⟨ppSmall_of_le hs le_rfl hr, he⟩
  refine ⟨ppShift_of_le ha hr, geo.1.2.le.trans (by omega), ⟨ppMixedWord B k, G⟩,
    ⟨hc, ppSmall_of_le hg (by omega) hr, ho, ?_⟩, rfl, rfl, eg⟩
  simpa [Node.width, chainWidth, ppMixedWord, factorWidth, ppMask, wg, Nat.add_comm] using
    Nat.add_le_add_right hv B.card

end Parisi
