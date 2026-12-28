module
public import Parisi.ShiftedFields.Statements.Variation

public section
open MeasureTheory
namespace Parisi
open Local

theorem sfTVBound_of_gap (mass : sfGapMassStatement) (diff : sfDifferenceStatement)
    (bound : sfAbsMeanStatement) : sfTVBoundStatement := by
  intro Y _ Q P _ _ f M hfQ hfP hM hb
  obtain ⟨hi, heq⟩ := diff Y Q P f hfQ hfP
  obtain ⟨hg, hm⟩ := mass Y Q P
  rw [abs_sub_comm, ← heq, ← hm]
  exact bound Y _ _ f M hg hi hM hb

theorem sfFieldTV_of_entropy (pinsker : sfPinskerStatement) (root : sfHalfRootStatement)
    (entropy : sfEntropyStatement) : sfFieldTVStatement := by
  intro I _ γ v hγ hv
  have hs : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact root _ _ _ (div_nonneg hs (by positivity))
    (pinsker I (fun _ => γ) (fun i => γ + v i)) (entropy I γ v hγ hv)

theorem sfComparison_of_tv (means : sfScaledMeanStatement) (tv : sfTVBoundStatement)
    (fields : sfFieldTVStatement) (normalize : sfNormalizeStatement) : sfComparisonStatement := by
  intro I _ γ v hγ hv f M hf hM hb
  obtain ⟨_, hp, ep⟩ := means I (fun i => γ + v i)
    (fun i => add_nonneg hγ.le (hv i)) f M hf hM hb
  obtain ⟨_, hq, eq⟩ := means I (fun _ => γ) (fun _ => hγ.le) f M hf hM hb
  rw [ep, eq]
  exact (tv _ _ _ f M hq hp hM hb).trans
    (normalize γ M (sqNorm v) _ hγ hM (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fields I γ v hγ hv).2)

end Parisi
