module
public import Parisi.OddExpansion.Statements.Components

public section
namespace Parisi
open Spatial

theorem oeOrient_of_mono (hmono : oeNodeMonoStatement) : oeOrientStatement := by
  intro d L N r m n v R u hs hu
  obtain ⟨hm, hn, hv, _, hok, he, hj, hsmall⟩ := hs
  obtain ⟨h0, hsum, hb, hu, hform, hw, hodd, hanti⟩ := hu
  have hchain := (hmono d L N r n v R n v (2*R) le_rfl le_rfl (by omega) hok).1
  have hwidth : (oeNode N u).width ≤ N.width := Nat.add_le_add_left hw _
  refine ⟨hwidth, hm.1, hn, hv, h0, hb, hu, ?_, he, hj, hanti, hsmall⟩
  rw [hsum]
  exact ⟨hchain, hform, hodd, hwidth.trans hok.2.2.2⟩

theorem oeOrientPin_of_orient (ho : oeOrientStatement) : oeOrientPinStatement := by
  intro d L N r A m n v R u B F hs hp hj hu
  obtain ⟨hw, h⟩ := ho d L N r m n v R u hs hu
  obtain ⟨hb, he, _, hf, _, hv, hpos, _⟩ := hp
  exact ⟨hw, h, hb, he, hf, (Nat.add_le_add_left hw _).trans hv, hpos, hj⟩

theorem oeAtSite_of_sum (ha : oeApplySumStatement) (he : oeExpectSumStatement)
    (hf : oeFormFirstStatement) (hc : oeApplyFirstStatement) : oeAtSiteStatement := by
  intro p d L law N r m n v R l hs hl i B F ht x
  have hok := hs.2.2.2.2.1
  have hprod : ∀ (U : Form d L) (s : ℕ), U.Valid n s →
      First n (fun σ => F σ x * applyChain N.chain U.value σ x) := by
    intro U s hu σ τ h
    exact congrArg₂ (· * ·) (ht x σ τ h)
      (hc d L N.chain r n R hok.1 U.value (hf d L U n s hu) x σ τ h)
  exact he d L p law _ l n i B _ (fun u σ => F σ x * applyChain N.chain u.form.value σ x)
    (hprod N.input R hok.2.1.1)
    (fun a h => hprod a.2.form (2*R) (hl.2.2.2 a h).2.2.2.2.1.1)
    (fun σ => ha d L N l hl.2.2.1 σ x (F σ x))

theorem oeRoot_of_atSite (ha : oeAtSiteStatement) (hf : oeFormFirstStatement)
    (hm : oeMeanSumStatement) : oeRootStatement := by
  intro p d L law N r m n v R l hs hl
  have hx := ha p d L law N r m n v R l hs hl
  constructor
  · intro i F hF
    exact (congrArg mean (funext (hx i ∅ F hF))).trans
      (hm d L _ l (fun u x => expect p i ∅ (fun σ => F σ x * applyChain N.chain u.form.value σ x)))
  · intro i B F hF
    exact hx i B F.value (hf d L F n R hF.1) 0

theorem oeFreeComponent_of_exchange (ho : oeOrientStatement) (hb : oeMergeStatement)
    (he : oeFreeErrorStatement) (hl : oeRegularLinearStatement) (hh : oeSignalsStatement)
    (hosc : oeOscStatement) : oeFreeComponentStatement := by
  intro p d L c hc law hη hchain hhigh hshort htaylor N r m n v R hs hr u hu
  obtain ⟨hw, hor⟩ := ho d L N r m n v R u hs hu
  obtain ⟨E, hE, hlocal⟩ := hshort _ m n v R _ _ hor
  obtain ⟨G, hG, ht⟩ := htaylor _ m n v R _ _ hor
  rw [hu.2.1] at hE hG
  refine ⟨oeBlend (1/2) (1/2) E G, hb d L E G N (oeNode N u) r c m n v R hc hs.1.1 hs.2.1
    rfl hw hE hG, ?_⟩
  intro i F hF
  rw [hl]
  exact he d L p i F c (len N.chain) m n v R hc hs.1.1 hs.2.1 hs.2.2.1 hη hr
    (hosc p d L law i n F hF) _ _ _ _ _ (hlocal i F hF) (ht i F hF)
    (hh p d L law hη hchain i (hhigh i) c G (oeNode N u) r m n R F hG hF)

theorem oePinComponent_of_exchange (ho : oeOrientPinStatement) (hb : oeMergeStatement)
    (hp : oeMergePinStatement) (he : oePinErrorStatement) (hl : oePinLinearStatement)
    (hv : oeValidMonoStatement) : oePinComponentStatement := by
  intro p d L c S T A hc hS hT law hshort htaylor B N F r m n v R hi hs hj hr u hu
  obtain ⟨hw, hor⟩ := ho d L N r A m n v R u B F hs hi hj hu
  obtain ⟨E, hE, hpos, hEV, hEW, hEM, hlocal⟩ := hshort _ m n v R _ _ B F hor
  obtain ⟨G, hG, hGV, hGW, hGM, ht⟩ := htaylor _ m n v R _ _ B F hor
  rw [hu.2.1] at hE hG
  have hjp := hi.2.2.2.2.2.2.1
  refine ⟨oeBlend (1/2) (1/2) E G, hb d L E G N (oeNode N u) r c m n v R hc hs.1.1 hs.2.1
    rfl hw hE hG, hp d L E G N (oeNode N u) r c m n v R B.card hc hs.1.1 hs.2.1 hw hjp hj
      hE hG hpos hEV hEW hEM hGV hGW hGM, ?_⟩
  intro i
  have hvE := hv d L E.correction n (8*R+4*m) (n+4*m) (8*R+4*m+3) (by omega) (by omega) hEV
  rw [hl p d L law _ _ E G _ _ hvE hGV]
  exact he d L p i m S T hS hT hr _ _ _ _ (hlocal i) (ht i)

end Parisi
