module
public import Parisi.ComparisonRecursion.Statements.Orders

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crCase_of_fit (hfit : CRFitStatement) : CRCaseStatement := by
  intro p d L B c A K m n v R h hb he
  obtain ⟨ho, ht⟩ := h.step m _ n v R he
  have hn := h.nums m _ n v R ho
  exact ⟨h, hb, he, hn, ht, (hfit p d L B c K m n v R h.base hn.range.1
    hn.etaB.1 hn.etaB.2).2⟩

theorem crRetain_of_split (hw : CRWordsStatement) (ht : CRTranslationStatement)
    (hv : CRConvStatement) (hs : CRSplitStatement) (hi : CRInputsStatement)
    (hx : CRPairStatement) (hy : CRPositiveStatement)
    (hz : CRMixStatement) : CRRetainStatement := by
  intro p d L B c A K m n v R h b s a a' G hmv ha ha' hne hg hwidth
  obtain ⟨ψ, hψ, hsize, hodd, heval⟩ := (hw.phi d L (n+4*m) (R+1) a a' b s ha ha'
    (Nat.le.step hmv.rb) (Nat.le.step hmv.rw)).2
  obtain ⟨hok, hj, hpin⟩ := hi d L B b s (A+1) m (n+4*m) (v+6*m) R a a' G ψ h.near
    h.enlarged hmv ha ha' hne hg hwidth hψ hsize hodd
  exact hz p d L B c A K m n v R h
    (fun i => expect p i B (fun σ => G.value σ 0 * row s a a' σ b))
    (fun i => pinnedPair p i B G [] (crShift b s a a').field)
    (fun i => (crNode s ψ).pin p i B G)
    (hs hv ht hw.first p d L c A K h.data B b s a a' _ _ G ψ ha ha' hg hψ heval)
    (hx p d L c A K h.data B m _ _ _ h.near (h.data.wide m _ _ _ _ h.enlarged).1
      h.num.etaB.1 G ⟨[], crShift b s a a'⟩ (b+b+s) hg hok hj)
    (hy p d L c A K h.data B (crNode s ψ) G (b+b+s) m _ _ _ hpin)

theorem crJetZero_of_terms (hw : CRWordsStatement) (ht : CRTermStatement)
    (hs : CRJetSumStatement) (hc : CRJetCostStatement) : CRJetZeroStatement := by
  intro p d L B c A K m n v R h b s F hmv hf j hj hj'
  cases j with
  | zero => omega
  | succ j =>
    have hh : j+1 ≤ 2*m := hj'.le
    have term := ht p d L B c A K m n v R h b s F j hmv hf hh
    rw [hs hw p d L B h.data.base b s n j (n+4*m) F (fun z hz => (term z hz).1)]
    exact hc p d L B c A K m n v R h j _ hh
      (hw.coeff hw.pairs p n m (n+2*j) (by omega)) (fun z hz => (term z hz).2)

end Parisi
