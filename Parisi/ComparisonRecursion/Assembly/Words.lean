module
public import Parisi.ComparisonRecursion.Statements.Words

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crWords_of_representations
    (hl : CRRepLinearStatement) (hs : CRRepSumStatement) (hm : CRRepMulStatement)
    (hp : CRRepPadStatement) (hf : CRRepFirstStatement) (hu : CRRepUnitStatement)
    (hφ : CRPhiStatement) (hn : CRNeighborStatement) (hr : CRRowBuildStatement)
    (ht : CRPairSumStatement) (hi : CRScoreIdentityStatement) (hc : CRCoeffStatement)
    (hb : CRScoreBuildStatement) (hj : CRJetBuildStatement) : CRWordsStatement := by
  have hrow := hr hn hφ hl hp
  have hscore := hb hl hs hm hφ hrow ht hi hc
  exact ⟨hf, hp, hm, hu, hφ, hrow, ht, hi, hc, hj hm hp hscore⟩

end Parisi
