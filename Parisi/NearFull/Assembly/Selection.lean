module
public import Parisi.NearFull.Statements.Selection

@[expose] public section
open Filter Set
namespace Parisi
open Local

theorem nfMissing_of_complete (complete : nfCompleteStatement) (calcMissing : nfMissingCalcStatement) :
    nfMissingStatement := by
  intro rid p V _ _ _ α hα
  obtain ⟨K, hv, hm, hs⟩ := complete V
  obtain ⟨_, _, h⟩ := rid p
  have hi := (h V K hv).2.1 α hα
  exact calcMissing V α _ hα.1 hi.1 (hi.2.1.trans hm) (hs α)

theorem nfPick_of_window (missing : nfMissingStatement) (least : nfMinStatement)
    (window : nfWindowStatement) (loss : nfLossMeanStatement) (arith : nfLossArithStatement)
    (nn : nfNonnegStatement) (near : nfLossNearStatement) : nfPickStatement := by
  intro rid p V _ _ _ K ε hv hε hint hg hd
  obtain ⟨_, _, h⟩ := rid p
  have hi := (h V K hv).2.1
  have hg0 : ∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ meanGap p K α := by
    intro α hα
    obtain ⟨s, _, hs⟩ := least V α hα (hi α hα).1
      (fun s => |increment p (retained K α s) - optimum p|)
    exact (abs_nonneg _).trans hs
  obtain ⟨α, ha, hα, hga⟩ := window _ ε hε hint hg0 hg
  have ha' : α ∈ Ioo (0 : ℝ) 1 := ⟨one_half_pos.trans ha.1, ha.2⟩
  have hstat := hi α ha'
  have hl : distinguished α (nfLoss p K α) < ε := by
    rw [loss, missing rid p V α ha', hstat.2.2.1, hstat.2.2.2.1]
    exact arith _ _ _ _ _ _ Fintype.card_pos hε.1 ha hα (nn V K).1 hd hga
  obtain ⟨s, hs, hsmall⟩ := least V α ha' hstat.1 (nfLoss p K α)
  have hn := nn s (retained K α s)
  exact ⟨α, ha, s, hs, near p V K ε α s hs hε.1 ha.2 hα hn.1 hn.2 (hsmall.trans_lt hl)⟩

theorem nfFixed_of_pick (pick : nfPickStatement) (small : nfSmallStatement) : nfFixedStatement := by
  intro rid ret p C D hD ε hε
  apply (small ret p C D hD ε hε.1).mono
  intro n hn
  exact pick rid p (D n).V (D n).K ε (D n).valid hε hn.1 hn.2.1 hn.2.2

theorem nfSelection_of_fixed (fixed : nfFixedStatement) (diag : nfDiagonalStatement)
    (fill : nfFillStatement) (limits : nfLimitsStatement) : nfSelectionStatement := by
  intro rid ret p C D hD
  obtain ⟨r, hr, hev⟩ := diag (fun n ε => ∃ α ∈ Ioo (1/2 : ℝ) 1,
    ∃ s : Finset (D n).V, s.Nonempty ∧ nfNear p (D n).K ε α s) (fixed rid ret p C D hD)
  obtain ⟨α, s, hall, hnear⟩ := fill p D r hev
  exact ⟨α, s, limits p D r α s hr hall hnear⟩

end Parisi
