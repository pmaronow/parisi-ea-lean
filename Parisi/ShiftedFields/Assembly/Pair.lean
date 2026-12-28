module
public import Parisi.ShiftedFields.Statements.Pair

public section
namespace Parisi
open Local

theorem sfGram_of_rows (evalRow : sfRowEvalStatement) (site : sfSiteGramStatement) :
    sfGramStatement := by
  intro I _ _ γ v hγ hv i j
  unfold sfMatrix
  rw [evalRow, evalRow]
  simp only [sfRow, Sum.elim_inl, Sum.elim_inr]
  by_cases h : sfSite i = sfSite j
  · simp only [ite_eq_left h]
    rw [h]
    exact site γ _ hγ (hv _) _ _
  · simp only [ite_eq_right h, mul_zero]

theorem sfPairImages_of_rows (evalRow : sfRowEvalStatement) : sfPairImagesStatement := by
  intro I _ _ γ v
  constructor <;> funext z <;> apply Prod.ext <;> funext i <;>
    simp [sfSplit, sfMatrix, evalRow I, sfSite, sfBond, sfCoeffs, shiftedPair,
      regressedPair, mul_assoc]

theorem sfPairLaw_of_gram (gram : sfGramStatement) (images : sfPairImagesStatement)
    (splitLaw : sfSplitLawStatement) : sfPairLawStatement := by
  classical
  intro G I _ γ v hγ hv
  have h := G.2.2.2.2 _ _ _ _ _ (gram I γ v hγ hv)
  obtain ⟨hs, hr⟩ := images I γ v
  rw [← hs, ← hr]
  exact splitLaw I _ _ h

theorem sfPairLaw_of_leaves (evalRow : sfRowEvalStatement) (site : sfSiteGramStatement)
    (splitLaw : sfSplitLawStatement) : sfPairLawStatement :=
  sfPairLaw_of_gram (sfGram_of_rows evalRow site) (sfPairImages_of_rows evalRow) splitLaw

end Parisi
