module

public import Parisi.Bands.Statements.Slack

@[expose] public section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

theorem bandsPositive_of_support (hs : BandsSignedOpenStatement)
    (hm : BandsSupportMassStatement) : BandsPositiveStatement := by
  intro ν Q hQ r I hI
  apply Filter.Eventually.mono hQ
  intro G hG j
  obtain ⟨hU, heq⟩ := hs.2 ν (I j) (hI j).1
  exact hm G (onSigned ν) hG _ hU (heq.symm ▸ (hI j).2)

theorem bandsOpen_of_weakLaws : BandsOpenStatement := by
  intro hw r I hI c
  have : BorelSpace (Law Signed) := (hw.1 Signed).1
  have ho : IsOpen (bandsEvent I c) := by
    unfold bandsEvent
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => hw.2.2.2.2.1 (I j) (hI j) c
  exact ⟨ho, ho.measurableSet⟩

theorem bandsThreshold_of_exhaustion (he : BandsExhaustionStatement)
    (hl : BandsFullLimitStatement) : BandsThresholdStatement := by
  intro Q r I hpos hm δ hδ
  obtain ⟨hmono, hu⟩ := he.2 I
  have ht := hl Q (fun n => bandsEvent I (bandsCut n)) hmono hm (by rw [hu]; exact hpos)
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt (sub_lt_self (1 : ℝ) hδ)).exists
  exact ⟨bandsCut n, he.1 n, hn⟩

theorem bandsSlack_of_threshold (hp : BandsPositiveStatement) (ho : BandsOpenStatement)
    (ht : BandsThresholdStatement) : BandsSlackStatement := by
  intro hw ν Q hQ r I hI δ hδ
  have hO := ho hw I (fun j => (hI j).1)
  obtain ⟨c, hc, hb⟩ := ht Q I (hp ν Q hQ I hI) (fun n => (hO (bandsCut n)).2) δ hδ
  exact ⟨c, hc, (hO c).1, (hO c).2, hb⟩

theorem bandsSlack_of_leaves (hs : BandsSignedOpenStatement) (hm : BandsSupportMassStatement)
    (he : BandsExhaustionStatement) (hl : BandsFullLimitStatement) : BandsSlackStatement :=
  bandsSlack_of_threshold (bandsPositive_of_support hs hm) bandsOpen_of_weakLaws
    (bandsThreshold_of_exhaustion he hl)

end Parisi
